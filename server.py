"""
Serveur tout-en-un pour la Mini App d'échecs :
  - sert index.html
  - gère les parties en ligne (WebSocket, horloges, nulle, abandon, revanche)
  - fait tourner le bot Telegram (/start, bouton « Jouer », liens d'invitation)

Variables d'environnement :
  TELEGRAM_TOKEN   token donné par @BotFather
  WEBAPP_URL       URL publique HTTPS de ce serveur (ex. https://echecs.onrender.com)
  PORT             port d'écoute (défaut 8080 ; fourni automatiquement par la plupart des hébergeurs)
  ALLOW_DEV        "1" pour tester dans un navigateur normal, sans Telegram (JAMAIS en production)
"""
import asyncio
import hashlib
import hmac
import json
import logging
import os
import random
import secrets
import time
from pathlib import Path
from urllib.parse import parse_qsl

import chess
from aiohttp import WSMsgType, web
from telegram import (
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    MenuButtonWebApp,
    Update,
    WebAppInfo,
)
from telegram.ext import Application, CommandHandler, ContextTypes

logging.basicConfig(format="%(asctime)s - %(levelname)s - %(message)s", level=logging.INFO)
log = logging.getLogger("chess")

TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
WEBAPP_URL = os.environ.get("WEBAPP_URL", "")
BASE_URL = WEBAPP_URL.rstrip("/") + "/"
PORT = int(os.environ.get("PORT", "8080"))
ALLOW_DEV = os.environ.get("ALLOW_DEV") == "1"
BASE_DIR = Path(__file__).parent

BOT_USERNAME = ""
ROOMS: dict[str, "Room"] = {}
MAX_ROOMS = 2000
ALLOWED_MINUTES = {0, 1, 3, 5, 10, 15, 30}      # 0 = sans limite
ALLOWED_INC = {0, 1, 2, 5, 10}

REASONS = {
    chess.Termination.CHECKMATE: "checkmate",
    chess.Termination.STALEMATE: "stalemate",
    chess.Termination.INSUFFICIENT_MATERIAL: "insufficient",
    chess.Termination.THREEFOLD_REPETITION: "repetition",
    chess.Termination.FIVEFOLD_REPETITION: "repetition",
    chess.Termination.FIFTY_MOVES: "fifty",
    chess.Termination.SEVENTYFIVE_MOVES: "fifty",
}


# ----------------------------------------------------------------------------
# Authentification Telegram (initData signée)
# ----------------------------------------------------------------------------
def authenticate(init_data: str):
    if ALLOW_DEV and init_data.startswith("dev:"):
        name = init_data[4:40] or "Dev"
        uid = int(hashlib.sha1(name.encode()).hexdigest()[:8], 16)
        return {"id": uid, "name": name}
    try:
        parsed = dict(parse_qsl(init_data, keep_blank_values=True))
        received = parsed.pop("hash", "")
        check = "\n".join(f"{k}={v}" for k, v in sorted(parsed.items()))
        secret = hmac.new(b"WebAppData", TOKEN.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calc, received):
            return None
        if time.time() - int(parsed.get("auth_date", "0")) > 7 * 86400:
            return None
        u = json.loads(parsed["user"])
        return {"id": int(u["id"]), "name": u.get("first_name") or u.get("username") or "Joueur"}
    except Exception:
        return None


# ----------------------------------------------------------------------------
# Salle de jeu
# ----------------------------------------------------------------------------
class Room:
    def __init__(self, rid: str, minutes: int, inc: int):
        self.id = rid
        self.minutes = minutes
        self.inc = inc
        self.players = {"w": None, "b": None}
        self.conns: dict = {}                    # websocket -> user id
        self.created = time.time()
        self.updated = time.time()
        self.reset()

    def reset(self):
        self.board = chess.Board()
        self.moves: list[str] = []
        self.clock = {"w": self.minutes * 60000, "b": self.minutes * 60000}
        self.turn_start = time.monotonic()
        self.result = None
        self.reason = None
        self.draw_by = None
        self.rematch: set[str] = set()

    # -- état --
    @property
    def started(self) -> bool:
        return all(self.players.values())

    def side_of(self, uid: int) -> str:
        for c in ("w", "b"):
            if self.players[c] and self.players[c]["id"] == uid:
                return c
        return "s"

    def join(self, user) -> str:
        s = self.side_of(user["id"])
        if s != "s":
            self.players[s]["name"] = user["name"]
            return s
        for c in ("w", "b"):
            if self.players[c] is None:
                self.players[c] = user
                return c
        return "s"                               # spectateur

    # -- horloge : démarre après le 1er coup de chaque camp --
    def clock_running(self) -> bool:
        return self.started and not self.result and self.minutes > 0 and len(self.moves) >= 2

    def remaining(self, side: str) -> int:
        ms = self.clock[side]
        if self.clock_running() and self.board.turn == (side == "w"):
            ms -= (time.monotonic() - self.turn_start) * 1000
        return max(0, int(ms))

    def finish(self, result: str, reason: str):
        self.result, self.reason, self.draw_by = result, reason, None
        self.updated = time.time()

    def check_flag(self) -> bool:
        if not self.clock_running():
            return False
        side = "w" if self.board.turn else "b"
        if self.remaining(side) > 0:
            return False
        self.clock[side] = 0
        winner = chess.BLACK if side == "w" else chess.WHITE
        if self.board.has_insufficient_material(winner):
            self.finish("1/2-1/2", "timeout")
        else:
            self.finish("0-1" if side == "w" else "1-0", "timeout")
        return True

    # -- coups --
    def apply_move(self, side: str, frm: str, to: str, promo: str):
        if side not in ("w", "b"):
            return "Vous ne jouez pas cette partie."
        if not self.started or self.result:
            return "La partie n'est pas en cours."
        if self.board.turn != (side == "w"):
            return "Ce n'est pas votre tour."
        try:
            mv = chess.Move.from_uci(frm + to + (promo if promo in ("q", "r", "b", "n") else ""))
        except ValueError:
            return "Coup invalide."
        if mv not in self.board.legal_moves:
            return "Coup illégal."
        now = time.monotonic()
        if self.clock_running():
            self.clock[side] -= (now - self.turn_start) * 1000
            if self.clock[side] <= 0:
                self.clock[side] = 0
                self.check_flag()
                return "Temps écoulé."
            self.clock[side] += self.inc * 1000
        self.board.push(mv)
        self.moves.append(mv.uci())
        self.turn_start = now
        self.draw_by = None
        self.updated = time.time()
        outcome = self.board.outcome(claim_draw=True)
        if outcome:
            self.finish(outcome.result(), REASONS.get(outcome.termination, "draw"))
        return None

    # -- communication --
    def snapshot(self, you: str) -> dict:
        return {
            "t": "state",
            "room": self.id,
            "you": you,
            "players": {c: (p["name"] if p else None) for c, p in self.players.items()},
            "moves": self.moves,
            "tc": {"min": self.minutes, "inc": self.inc},
            "clock": {"w": self.remaining("w"), "b": self.remaining("b")},
            "running": self.clock_running(),
            "turn": "w" if self.board.turn else "b",
            "started": self.started,
            "result": self.result,
            "reason": self.reason,
            "draw_by": self.draw_by,
            "rematch": sorted(self.rematch),
        }

    async def broadcast(self):
        self.updated = time.time()
        for ws, uid in list(self.conns.items()):
            try:
                await ws.send_json(self.snapshot(self.side_of(uid)))
            except Exception:
                self.conns.pop(ws, None)


def drop_if_empty(room):
    if room and not room.started and not room.conns:
        ROOMS.pop(room.id, None)


# ----------------------------------------------------------------------------
# WebSocket
# ----------------------------------------------------------------------------
async def ws_handler(request):
    ws = web.WebSocketResponse(heartbeat=20)
    await ws.prepare(request)
    user = None
    room: Room | None = None

    try:
        async for msg in ws:
            if msg.type != WSMsgType.TEXT:
                continue
            try:
                data = json.loads(msg.data)
            except ValueError:
                continue
            t = data.get("t")

            if t == "auth":
                user = authenticate(str(data.get("initData", "")))
                if not user:
                    await ws.send_json({"t": "error", "msg": "Authentification invalide.", "fatal": True})
                    break
                await ws.send_json({"t": "authed", "bot": BOT_USERNAME})
                continue
            if not user:
                continue

            # ---- création / rejoindre / quitter ----
            if t == "create":
                if len(ROOMS) >= MAX_ROOMS:
                    await ws.send_json({"t": "error", "msg": "Serveur plein, réessayez plus tard.", "fatal": True})
                    continue
                if room:
                    room.conns.pop(ws, None)
                    drop_if_empty(room)
                minutes = data.get("minutes", 5)
                inc = data.get("inc", 0)
                minutes = minutes if minutes in ALLOWED_MINUTES else 5
                inc = inc if inc in ALLOWED_INC else 0
                rid = secrets.token_hex(3)
                room = Room(rid, minutes, inc)
                ROOMS[rid] = room
                pref = data.get("color", "r")
                side = pref if pref in ("w", "b") else random.choice("wb")
                room.players[side] = user
                room.conns[ws] = user["id"]
                await room.broadcast()
                continue

            if t == "join":
                r = ROOMS.get(str(data.get("room", ""))[:12])
                if not r:
                    await ws.send_json({"t": "error", "msg": "Partie introuvable ou expirée.", "fatal": True})
                    continue
                if room and room is not r:
                    room.conns.pop(ws, None)
                    drop_if_empty(room)
                room = r
                room.join(user)
                room.conns[ws] = user["id"]
                await room.broadcast()
                continue

            if t == "leave":
                if room:
                    room.conns.pop(ws, None)
                    drop_if_empty(room)
                    room = None
                continue

            if not room:
                continue
            side = room.side_of(user["id"])

            # ---- actions de jeu ----
            if t == "move":
                err = room.apply_move(
                    side,
                    str(data.get("from", ""))[:2],
                    str(data.get("to", ""))[:2],
                    str(data.get("promotion", ""))[:1],
                )
                if err:
                    await ws.send_json({"t": "error", "msg": err})
                    await ws.send_json(room.snapshot(side))     # resynchronise le client
                else:
                    await room.broadcast()

            elif t == "resign" and side in ("w", "b") and room.started and not room.result:
                room.finish("0-1" if side == "w" else "1-0", "resign")
                await room.broadcast()

            elif t == "draw_offer" and side in ("w", "b") and room.started and not room.result:
                room.draw_by = side
                await room.broadcast()

            elif t == "draw_accept" and side in ("w", "b") and room.draw_by and room.draw_by != side and not room.result:
                room.finish("1/2-1/2", "agreement")
                await room.broadcast()

            elif t == "draw_decline" and side in ("w", "b") and room.draw_by and room.draw_by != side:
                room.draw_by = None
                await room.broadcast()

            elif t == "rematch" and side in ("w", "b") and room.result:
                room.rematch.add(side)
                if len(room.rematch) == 2:
                    room.players["w"], room.players["b"] = room.players["b"], room.players["w"]
                    room.reset()
                await room.broadcast()
    finally:
        if room:
            room.conns.pop(ws, None)
            drop_if_empty(room)
    return ws


# ----------------------------------------------------------------------------
# Tâche de fond : drapeaux (temps écoulé) et nettoyage
# ----------------------------------------------------------------------------
async def ticker():
    while True:
        await asyncio.sleep(0.5)
        now = time.time()
        for rid, room in list(ROOMS.items()):
            try:
                if room.check_flag():
                    await room.broadcast()
                idle = now - room.updated
                if (not room.conns and idle > 3600) or idle > 86400:
                    ROOMS.pop(rid, None)
            except Exception:
                log.exception("ticker")


# ----------------------------------------------------------------------------
# HTTP
# ----------------------------------------------------------------------------
async def index(request):
    return web.FileResponse(BASE_DIR / "index.html", headers={"Cache-Control": "no-store"})


async def health(request):
    return web.Response(text="ok")


# ----------------------------------------------------------------------------
# Bot Telegram
# ----------------------------------------------------------------------------
async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    arg = context.args[0] if context.args else ""
    if arg.startswith("room_"):
        rid = "".join(ch for ch in arg[5:] if ch.isalnum())[:12]
        kb = InlineKeyboardMarkup([[InlineKeyboardButton(
            "♟ Rejoindre la partie", web_app=WebAppInfo(url=f"{BASE_URL}?room={rid}"))]])
        await update.message.reply_text("Tu es invité à une partie d'échecs !", reply_markup=kb)
        return
    kb = InlineKeyboardMarkup([[InlineKeyboardButton(
        "♟ Jouer aux échecs", web_app=WebAppInfo(url=BASE_URL))]])
    await update.message.reply_text(
        "Bienvenue ! Joue contre le bot, à deux sur le même téléphone, "
        "ou défie un ami en ligne.", reply_markup=kb)


async def main():
    global BOT_USERNAME
    if not TOKEN or not WEBAPP_URL.startswith("https://"):
        raise SystemExit("Définissez TELEGRAM_TOKEN et WEBAPP_URL (en https://).")

    tg_app = Application.builder().token(TOKEN).build()
    tg_app.add_handler(CommandHandler(["start", "play"], cmd_start))

    web_app = web.Application()
    web_app.add_routes([web.get("/", index), web.get("/health", health), web.get("/ws", ws_handler)])

    await tg_app.initialize()
    await tg_app.start()
    BOT_USERNAME = (await tg_app.bot.get_me()).username
    await tg_app.bot.set_chat_menu_button(
        menu_button=MenuButtonWebApp(text="♟ Jouer", web_app=WebAppInfo(url=BASE_URL)))
    await tg_app.updater.start_polling()

    runner = web.AppRunner(web_app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    task = asyncio.create_task(ticker())
    log.info("Serveur prêt sur le port %s — bot @%s", PORT, BOT_USERNAME)

    try:
        await asyncio.Event().wait()
    finally:
        task.cancel()
        await tg_app.updater.stop()
        await tg_app.stop()
        await tg_app.shutdown()
        await runner.cleanup()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
