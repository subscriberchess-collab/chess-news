from __future__ import annotations

import argparse
import base64
from functools import lru_cache
from collections import Counter
from contextlib import contextmanager
import asyncio
import hashlib
import html
import io
import json
import logging
import os
import re
import sqlite3
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from difflib import SequenceMatcher
from pathlib import Path
from typing import Any

import chess
import chess.pgn
from email.utils import parsedate_to_datetime
from PIL import Image, ImageDraw, ImageFont

try:
    import httpx
except ImportError:
    httpx = None

try:
    from telegram import InlineKeyboardButton, InlineKeyboardMarkup, Update
    from telegram.error import TimedOut, InvalidToken
    from telegram.ext import Application, CallbackQueryHandler, CommandHandler
except ImportError:
    InlineKeyboardButton = InlineKeyboardMarkup = Update = TimedOut = InvalidToken = None
    Application = CallbackQueryHandler = CommandHandler = None


# ==============================================================================
# 1. CONFIGURATION & CONSTANTS
# ==============================================================================

LOG = logging.getLogger("ccw_chesswire")
logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
)

ROOT = Path(__file__).resolve().parent
# Load configuration before reading any environment variables.
try:
    from dotenv import load_dotenv
except ImportError:
    if (ROOT / ".env").exists():
        raise SystemExit("Install python-dotenv: python -m pip install python-dotenv")
else:
    load_dotenv(ROOT / ".env", override=False, encoding="utf-8-sig")
DB_PATH = str(ROOT / os.getenv("DATABASE_PATH", "data/ccw_chesswire.sqlite"))
IST = timezone(timedelta(hours=5, minutes=30))

raw_channel = os.getenv("TELEGRAM_CHANNEL_ID", "").strip()
CHANNEL = int(raw_channel) if raw_channel.lstrip("-").isdigit() else raw_channel
NEWS_MAX_AGE_HOURS = int(os.getenv("NEWS_MAX_AGE_HOURS", "48"))
# HTTP request URLs may contain Telegram credentials; never log them.
logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("httpcore").setLevel(logging.WARNING)

def safe_error(exc):
    text = str(exc)
    token = os.getenv("TELEGRAM_BOT_TOKEN", "")
    if token:
        text = text.replace(token, "[REDACTED]")
    text = re.sub(r"\b\d{5,}:[A-Za-z0-9_-]{20,}", "[REDACTED]", text)
    return f"{type(exc).__name__}: {text[:350]}"

OWNERS = {
    int(x.strip())
    for x in os.getenv("OWNER_TELEGRAM_IDS", "").split(",")
    if x.strip().isdigit()
}

PUZZLE_HOUR = int(os.getenv("PUZZLE_HOUR", "20"))
DEFAULT_THRESHOLD = int(os.getenv("DEFAULT_THRESHOLD", "75"))
DEFAULT_DAILY_LIMIT = int(os.getenv("DEFAULT_DAILY_LIMIT", "3"))
HARD_DAILY_LIMIT = int(os.getenv("HARD_DAILY_LIMIT", "8"))
MIN_INTERVAL_MINUTES = int(os.getenv("MIN_INTERVAL_MINUTES", "60"))

FEEDS = [
    ("Chess.com News", "https://www.chess.com/rss/news"),
    ("ChessBase News", "https://en.chessbase.com/feed"),
    ("Lichess News", "https://lichess.org/@/Lichess/blog.atom"),
]
LICHESS_DAILY_URL = "https://lichess.org/api/puzzle/daily"

LOCK = asyncio.Lock()

HIGH_KEYWORDS = [
    "world chess championship",
    "candidates tournament",
    "world cup",
    "grand swiss",
    "olympiad",
    "tata steel",
    "norway chess",
    "grand chess tour",
    "freestyle chess",
    "2800",
    "champion",
    "fide",
]

MEDIUM_KEYWORDS = [
    "grandmaster",
    "gm ",
    "super-gm",
    "upset",
    "rapid",
    "blitz",
    "classical",
    "praggnanandhaa",
    "gukesh",
    "arjun erigaisi",
    "viswanathan anand",
    "vidit",
    "nihal sarin",
    "koneru humpy",
    "vaishali",
]

LOW_KEYWORDS = [
    "titled tuesday",
    "giveaway",
    "merch",
    "discount",
    "sale",
    "stream",
    "twitch",
    "speed chess",
]

SENSITIVE_KEYWORDS = [
    "cheating",
    "cheat",
    "allegation",
    "accusation",
    "lawsuit",
    "scandal",
    "ban",
    "ethics",
    "fraud",
]

HELP_TEXT = (
    "/chats /addchat ID|@username /usechat ID /removechat ID /register\n"
    "/status /diagnose /testchannel /scan /queue /puzzle /puzzlenow /restore ID /preview ID /edit ID new caption "
    "/mode manual|hybrid|auto /arm /disarm /pause /resume "
    "/threshold N /limit N /sources /history /reconcile ID sent|retry /help"
)


# ==============================================================================
# 2. TIME & DATABASE PERSISTENCE
# ==============================================================================

def now() -> datetime:
    return datetime.now(timezone.utc)


def stamp(dt: datetime | None = None) -> str:
    return (dt or now()).astimezone(IST).strftime("%Y-%m-%d %H:%M IST")


def day_key(dt: datetime | None = None) -> str:
    return (dt or now()).astimezone(IST).strftime("%Y-%m-%d")


@contextmanager
def db(path: str | None = None):
    target = Path(path or DB_PATH)
    target.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(target), timeout=30.0)
    try:
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA foreign_keys = ON;")
        conn.execute("PRAGMA journal_mode = WAL;")
        with conn:
            yield conn
    finally:
        conn.close()


def put(key: str, value: Any) -> None:
    with db() as c:
        c.execute(
            """
            INSERT INTO settings (k, v) VALUES (?, ?)
            ON CONFLICT(k) DO UPDATE SET v = excluded.v
            """,
            (key, str(value)),
        )


def setting(key: str, default: str = "") -> str:
    with db() as c:
        row = c.execute("SELECT v FROM settings WHERE k = ?", (key,)).fetchone()
    return row["v"] if row else default


def audit(action: str, detail: str | int) -> None:
    with db() as c:
        c.execute(
            "INSERT INTO audit_log (ts, action, detail) VALUES (?, ?, ?)",
            (now().isoformat(), action, str(detail)),
        )


def init() -> None:
    with db() as c:
        c.executescript(
            """
            CREATE TABLE IF NOT EXISTS destinations (
                chat_id INTEGER PRIMARY KEY, title TEXT NOT NULL, kind TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS settings (
                k TEXT PRIMARY KEY,
                v TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS source_health (
                source TEXT PRIMARY KEY,
                status TEXT NOT NULL,
                ts TEXT NOT NULL,
                detail TEXT NOT NULL DEFAULT ''
            );

            CREATE TABLE IF NOT EXISTS seen_urls (
                url TEXT PRIMARY KEY,
                first_seen TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS posts (
                id TEXT PRIMARY KEY,
                kind TEXT NOT NULL,
                title TEXT NOT NULL,
                score INTEGER NOT NULL,
                confidence INTEGER NOT NULL DEFAULT 75,
                sensitive INTEGER NOT NULL DEFAULT 0,
                state TEXT NOT NULL DEFAULT 'pending',
                payload TEXT NOT NULL,
                error TEXT,
                created_at TEXT NOT NULL,
                sent_at TEXT,
                sent_day TEXT,
                tg_message_id TEXT
            );

            CREATE TABLE IF NOT EXISTS audit_log (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                ts TEXT NOT NULL,
                action TEXT NOT NULL,
                detail TEXT NOT NULL
            );

            UPDATE posts
            SET state = 'uncertain',
                error = COALESCE(error, 'Interrupted while sending; verify channel before retry')
            WHERE state = 'sending';
            """
        )
        defaults = {
            "mode": "manual",
            "armed": "0",
            "paused": "0",
            "threshold": str(DEFAULT_THRESHOLD),
            "daily_limit": str(DEFAULT_DAILY_LIMIT),
            "hard_limit": str(HARD_DAILY_LIMIT),
            "last_scan": "never",
            "last_sent_at": "",
        }
        for k, v in defaults.items():
            c.execute("INSERT OR IGNORE INTO settings (k, v) VALUES (?, ?)", (k, v))


def active_chat():
    value = setting("active_chat", "")
    if value:
        return int(value)
    # Explicit removal must not silently reactivate the old environment target.
    return None if setting("destination_configured", "0") == "1" else (CHANNEL or None)


def chat_arg(value):
    value = value.strip()
    if value.startswith("@") and len(value) > 1:
        return value
    if re.fullmatch(r"-\d+", value):
        return int(value)
    raise ValueError("Use @username or the complete negative Telegram chat ID.")


async def validate_chat(bot, target):
    if target is None:
        raise ValueError("No destination. Use /addchat or /register in your group.")
    chat = await bot.get_chat(target)
    if chat.type not in ("group", "supergroup", "channel"):
        raise ValueError("Only groups and channels are supported.")
    member = await bot.get_chat_member(chat.id, bot.id)
    if member.status not in ("administrator", "creator"):
        raise ValueError("Make the bot an administrator in this group or channel.")
    if chat.type == "channel" and not getattr(member, "can_post_messages", False) and member.status != "creator":
        raise ValueError("Grant the bot Post Messages permission.")
    return chat


def save_chat(chat, select=False):
    with db() as c:
        c.execute("INSERT INTO destinations(chat_id,title,kind) VALUES(?,?,?) ON CONFLICT(chat_id) DO UPDATE SET title=excluded.title,kind=excluded.kind", (chat.id, chat.title or str(chat.id), chat.type))
        if select:
            for key, value in (("active_chat",str(chat.id)),("destination_configured","1"),("armed","0")):
                c.execute("INSERT INTO settings(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v", (key,value))


async def register_group(update, context):
    user, chat = update.effective_user, update.effective_chat
    if not user or user.id not in OWNERS or not chat:
        return
    if chat.type == "private":
        await update.message.reply_text("For a private group, add me as admin and send /register inside it. Then return here and use /chats. For public chats use /addchat @username.")
        return
    if chat.type not in ("group","supergroup"):
        return
    async with LOCK:
        try:
            checked = await validate_chat(context.bot, chat.id)
            save_chat(checked)
            await update.message.reply_text("Registered. In the bot's private chat, use /chats then /usechat " + str(chat.id) + ". No posting enabled.")
        except Exception as exc:
            await update.message.reply_text("Registration failed: " + safe_error(exc))


def make_post_id(kind: str, seed: str) -> str:
    digest = hashlib.sha256(f"{kind}:{seed}".encode("utf-8")).hexdigest()[:24]
    prefix = "p" if kind == "puzzle" else "n"
    return f"{prefix}{digest}"


def addpost(
    post_id: str,
    kind: str,
    title: str,
    payload: dict[str, Any],
    score: int,
    confidence: int = 75,
    sensitive: int = 0,
) -> int:
    with db() as c:
        existing = c.execute(
            "SELECT 1 FROM posts WHERE id = ? OR (kind = ? AND lower(title) = lower(?))",
            (post_id, kind, title.strip()),
        ).fetchone()
        if existing:
            return 0
        c.execute(
            """
            INSERT INTO posts (id, kind, title, score, confidence, sensitive, state, payload, created_at)
            VALUES (?, ?, ?, ?, ?, ?, 'pending', ?, ?)
            """,
            (
                post_id,
                kind,
                title.strip(),
                int(score),
                int(confidence),
                int(sensitive),
                json.dumps(payload, ensure_ascii=True),
                now().isoformat(),
            ),
        )
    return 1


def getpost(post_id: str) -> dict[str, Any] | None:
    with db() as c:
        row = c.execute("SELECT * FROM posts WHERE id = ?", (post_id,)).fetchone()
    return dict(row) if row else None


def pending() -> list[dict[str, Any]]:
    with db() as c:
        rows = c.execute(
            "SELECT * FROM posts WHERE state = 'pending' ORDER BY score DESC, created_at ASC"
        ).fetchall()
    return [dict(r) for r in rows]


def counts(target_day: str | None = None) -> dict[str, int]:
    day = target_day or day_key()
    with db() as c:
        rows = c.execute(
            "SELECT kind, COUNT(*) AS cnt FROM posts WHERE state = 'sent' AND sent_day = ? GROUP BY kind",
            (day,),
        ).fetchall()
    out = {"news": 0, "puzzle": 0, "total": 0}
    for r in rows:
        out[r["kind"]] = int(r["cnt"])
        out["total"] += int(r["cnt"])
    return out


# ==============================================================================
# 3. EDITORIAL INTELLIGENCE & DUPLICATE CLUSTERING
# ==============================================================================

def urlclean(raw_url: str) -> str:
    parsed = urllib.parse.urlsplit(raw_url.strip())
    kept_params = [
        (k, v)
        for k, v in urllib.parse.parse_qsl(parsed.query, keep_blank_values=True)
        if not k.lower().startswith(("utm_", "fbclid", "gclid", "mc_cid", "mc_eid"))
    ]
    clean_query = urllib.parse.urlencode(kept_params)
    netloc = parsed.netloc.lower()
    path = parsed.path.rstrip("/") or "/"
    return urllib.parse.urlunsplit((parsed.scheme.lower() or "https", netloc, path, clean_query, ""))


def norm_title(title: str) -> str:
    cleaned = re.sub(r"[^a-z0-9\s]", " ", title.lower())
    return re.sub(r"\s+", " ", cleaned).strip()


def similar(a: str, b: str, ratio: float = 0.85) -> bool:
    na, nb = norm_title(a), norm_title(b)
    if not na or not nb:
        return False
    if re.findall(r"\d+", na) != re.findall(r"\d+", nb):
        return False
    if na == nb:
        return True
    return SequenceMatcher(None, na, nb).ratio() >= ratio


def is_sensitive(text: str) -> bool:
    low = text.lower()
    return any(word in low for word in SENSITIVE_KEYWORDS)


def importance(title: str, summary: str = "") -> int:
    text = f"{title} {summary}".lower()
    if any(w in text for w in LOW_KEYWORDS) and not any(
        w in text for w in ["world chess championship", "candidates tournament", "olympiad", "world cup"]
    ):
        return 20

    score = 45
    for kw in HIGH_KEYWORDS:
        if kw in text:
            score += 18
    for kw in MEDIUM_KEYWORDS:
        if kw in text:
            score += 9
    if "india" in text or "indian" in text:
        score += 8
    return max(0, min(100, score))


# ==============================================================================
# 4. NEWS SOURCE AGGREGATION
# ==============================================================================

def publication_date(value):
    try:
        try:
            dt = datetime.fromisoformat(value.replace("Z", "+00:00"))
        except ValueError:
            dt = parsedate_to_datetime(value)
        return dt.replace(tzinfo=dt.tzinfo or timezone.utc).astimezone(timezone.utc)
    except (ValueError, TypeError, AttributeError, OverflowError):
        return None


def parse_rss_items(xml_text: str, source_name: str) -> list[dict[str, str]]:
    root = ET.fromstring(xml_text)
    local = lambda el: el.tag.rsplit("}", 1)[-1]
    if local(root) not in {"rss", "feed", "RDF"}:
        raise ValueError("Response is not RSS or Atom")
    items = []
    for entry in root.iter():
        if local(entry) not in {"item", "entry"}:
            continue
        fields = {}
        links = []
        for child in entry:
            key = local(child)
            if key == "link" and child.attrib.get("rel", "alternate") == "alternate":
                links.append(child.attrib.get("href") or (child.text or ""))
            fields.setdefault(key, " ".join(child.itertext()).strip())
        clean = lambda value: re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", html.unescape(value))).strip()
        title = clean(fields.get("title", ""))
        link = next((x.strip() for x in links if x.strip()), "")
        if title and urllib.parse.urlsplit(link).scheme in {"http", "https"}:
            items.append(dict(source=source_name, title=title, url=urlclean(link),
                summary=clean(fields.get("description") or fields.get("summary") or fields.get("content") or ""),
                published=fields.get("pubDate") or fields.get("published") or fields.get("date") or fields.get("updated") or ""))
    return items


def ingest(item, stats=None):
    def result(reason, added=0):
        if stats is not None:
            stats[reason] += 1
        return added
    dt = publication_date(item["published"])
    if not dt:
        return result("undated")
    if dt < now()-timedelta(hours=NEWS_MAX_AGE_HOURS):
        return result("stale")
    if dt > now()+timedelta(minutes=15):
        return result("future")
    with db() as c:
        if c.execute("SELECT 1 FROM seen_urls WHERE url=?", (item["url"],)).fetchone():
            return result("duplicate")
        ev = {k: item[k] for k in ("source", "url", "published")}
        recent = c.execute("SELECT * FROM posts WHERE kind='news' AND created_at>=?", ((now()-timedelta(hours=NEWS_MAX_AGE_HOURS)).isoformat(),)).fetchall()
        match = next((r for r in recent if similar(r["title"], item["title"], .92) and re.findall(r"\d+", r["title"]) == re.findall(r"\d+", item["title"])), None)
        sensitive = int(is_sensitive(item["title"]+" "+item["summary"]))
        if match:
            payload = json.loads(match["payload"])
            if ev["url"] not in {e["url"] for e in payload.get("evidence", [])}:
                payload.setdefault("evidence", []).append(ev)
            payload["sources"] = sorted({e["source"] for e in payload["evidence"]})
            c.execute("UPDATE posts SET payload=?, confidence=?, sensitive=max(sensitive,?) WHERE id=?", (json.dumps(payload), 90 if len(payload["sources"])>=2 else 70, sensitive, match["id"]))
            added = 0
        else:
            payload = dict(title=item["title"], summary=item["summary"][:280], sources=[item["source"]], evidence=[ev], url=item["url"])
            pid = make_post_id("news", item["url"])
            added = c.execute("INSERT OR IGNORE INTO posts(id,kind,title,score,confidence,sensitive,state,payload,created_at) VALUES(?,?,?,?,?,?,'pending',?,?)", (pid,"news",item["title"],importance(item["title"],item["summary"]),70,sensitive,json.dumps(payload),now().isoformat())).rowcount
        c.execute("INSERT OR IGNORE INTO seen_urls VALUES (?,?)", (item["url"],stamp()))
        return result("new" if added else ("clustered" if match else "duplicate"), added)


async def fetch_response(client, url):
    for attempt in range(3):
        try:
            resp = await client.get(url)
            if resp.status_code == 429:
                raise RuntimeError("HTTP 429: rate limited; retry on next scan")
            resp.raise_for_status()
            return resp
        except (httpx.TransportError, httpx.HTTPStatusError) as exc:
            if attempt == 2 or (isinstance(exc,httpx.HTTPStatusError) and exc.response.status_code < 500):
                raise
            await asyncio.sleep(2**attempt)


def health(source, status, detail):
    with db() as c:
        c.execute("INSERT OR REPLACE INTO source_health VALUES (?,?,?,?)", (source,status,stamp(),detail[:400]))


async def scan() -> int:
    if httpx is None:
        raise RuntimeError("Install httpx")
    total = 0
    async with httpx.AsyncClient(timeout=15, follow_redirects=True, headers={"User-Agent":"CCW-ChessWire/2.0"}) as client:
        for source, url in FEEDS:
            try:
                resp = await fetch_response(client,url)
                items = parse_rss_items(resp.text,source)
                stats = Counter()
                added = sum(ingest(item, stats) for item in items)
                total += added
                detail = (f"HTTP {resp.status_code}; parsed {len(items)}; new {added}; "
                          + "; ".join(f"{key} {stats[key]}" for key in ("duplicate", "clustered", "stale", "undated", "future")))
                health(source,"ok" if items else "empty",detail)
            except Exception as exc:
                health(source,"error",safe_error(exc))
                LOG.warning("Feed %s: %s",source,safe_error(exc))
    put("last_scan",stamp())
    return total


# ==============================================================================
# 5. CHESS PUZZLE ENGINE & VALIDATION
# ==============================================================================

def puzzle_payload(raw: dict[str, Any]) -> dict[str, Any]:
    pgn_text = (raw.get("game") or {}).get("pgn", "")
    puz = raw.get("puzzle") or {}
    if not pgn_text or not puz.get("id"):
        raise ValueError("Missing puzzle game or identifier")
    # Lichess supplies SAN movetext; explicitly validate each token for unnumbered games.
    if re.fullmatch(r"[A-Za-z0-9+#=O\-\s]+", pgn_text.strip()) and not re.search(r"\d+\.",pgn_text):
        board = chess.Board()
        all_moves = []
        for token in pgn_text.split():
            if token in {"1-0","0-1","1/2-1/2","*"}: break
            move = board.parse_san(token)
            if not move: raise ValueError("Null move in game")
            all_moves.append(move)
            board.push(move)
        board = chess.Board()
    else:
        game = chess.pgn.read_game(io.StringIO(pgn_text))
        if game is None or game.errors:
            raise ValueError("Invalid puzzle PGN")
        board = game.board()
        all_moves = list(game.mainline_moves())
    setup_plies = int(puz["initialPly"]) + 1
    if not 1 <= setup_plies <= len(all_moves):
        raise ValueError("Puzzle initialPly outside game")
    for move in all_moves[:setup_plies]:
        if move not in board.legal_moves: raise ValueError("Illegal setup move")
        board.push(move)
    validated_board(board.fen())

    uci_moves = list(puz.get("solution") or [])
    if not uci_moves:
        raise ValueError("Puzzle has no solution moves")

    san_list: list[str] = []
    work_board = board.copy()
    for uci_str in uci_moves:
        move = chess.Move.from_uci(uci_str)
        if move not in work_board.legal_moves:
            raise ValueError(f"Illegal puzzle move: {uci_str}")
        san_list.append(work_board.san(move))
        work_board.push(move)

    puz_id = str(puz.get("id", "daily"))
    return {
        "puzzle_id": puz_id,
        "last_move": all_moves[setup_plies-1].uci(),
        "fen": board.fen(),
        "turn": "white" if board.turn == chess.WHITE else "black",
        "solution": uci_moves,
        "san": san_list,
        "rating": int(puz.get("rating", 1600)),
        "url": f"https://lichess.org/training/{puz_id}",
    }


async def get_puzzle(fresh_only: bool = False) -> dict[str, Any]:
    if httpx is not None:
        try:
            async with httpx.AsyncClient(timeout=15.0) as client:
                resp = await fetch_response(client, LICHESS_DAILY_URL)
                payload = puzzle_payload(resp.json())
                pid = make_post_id("puzzle", payload["puzzle_id"])
                title = f"CCW Daily Puzzle #{payload['puzzle_id']} ({payload['rating']})"
                addpost(pid, "puzzle", title, payload, score=65, confidence=95, sensitive=0)
                with db() as c:
                    old = c.execute("SELECT payload,state FROM posts WHERE id=?", (pid,)).fetchone()
                    if old and old["state"] not in {"sent", "sending", "uncertain"}:
                        prior = json.loads(old["payload"])
                        if "edited_caption" in prior:
                            payload["edited_caption"] = prior["edited_caption"]
                        c.execute("UPDATE posts SET payload=? WHERE id=?", (json.dumps(payload),pid))
                post = getpost(pid)
                if post:
                    health("Lichess daily", "ok", "Validated puzzle " + payload["puzzle_id"])
                    return post
        except Exception as exc:
            health("Lichess daily", "error", safe_error(exc))
            LOG.warning("Lichess puzzle fetch failed: %s", safe_error(exc))

    if fresh_only:
        raise RuntimeError("Could not retrieve today's live puzzle. Check /sources and retry.")
    with db() as c:
        row = c.execute(
            "SELECT * FROM posts WHERE kind = 'puzzle' AND state = 'pending' ORDER BY created_at DESC LIMIT 1"
        ).fetchone()
    if row:
        return dict(row)
    raise RuntimeError("No puzzle available")


# ==============================================================================
# 6. BRANDED GRAPHICS & CAPTION GENERATION
# ==============================================================================

def _load_font(size: int, bold: bool = False) -> ImageFont.FreeTypeFont | ImageFont.ImageFont:
    candidates = (
        [
            "C:/Windows/Fonts/segoeui.ttf",
            "C:/Windows/Fonts/arial.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf",
        ]
        if not bold
        else [
            "C:/Windows/Fonts/segoeuib.ttf",
            "C:/Windows/Fonts/arialbd.ttf",
            "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
        ]
    )
    for path in candidates:
        if os.path.exists(path):
            try:
                return ImageFont.truetype(path, size=size)
            except OSError:
                continue
    return ImageFont.load_default()


def _wrap_lines(draw: ImageDraw.ImageDraw, text: str, font: ImageFont.ImageFont, max_width: int) -> list[str]:
    words = text.split()
    if not words:
        return []
    lines: list[str] = []
    cur = words[0]
    for w in words[1:]:
        trial = f"{cur} {w}"
        bbox = draw.textbbox((0, 0), trial, font=font)
        if (bbox[2] - bbox[0]) <= max_width:
            cur = trial
        else:
            lines.append(cur)
            cur = w
    lines.append(cur)
    return lines


# Embedded raster artwork generated from DejaVu Sans chess silhouettes.
# No installed chess font, SVG library, or asset downloads are required.
_PIECE_SPRITES = (
    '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'
    'x/nDfPoc7XoMdakJHtCrIz06vWKsel9RtWdlhKR4mmDzW8+aJZA+3dqliZsqVCAf7V5xiGY5Qro62Zim/7h1+y77D/6V7hvk6PGT'
    'Dus1FrMpMh02wwxswbBu3bpD+x5DOfCbZ2Njz75DNGnTm+Mn7ErNB0B/i9kUU2hpj0ygAZ6p5XE6pKcCsFs+wA4CcEAs3xwe+f9a'
    'BWC3NcBYzKYVWE2AAZg17zNmz/dMcbvvwB80a9fPaOJ/H2t6tJTM59j80v38MrP801kex18xnz5H2+6v0arzq+zaeyBRLvLRo8d8'
    'sWI9dRq1562xMwi9ddvtfbNnC6ZUCZVCBfJ5ZO68YcuP1G7UjuGjpjgHmkswrly9zqQZH1G1XiuWr1jvMgBrtAKptzcL3p9oFOa9'
    'gM8VVSuYGNealnyAu+s/mjdpSHBQ1rRzYx1f4bc/7XEgegJT5VsswRmkT5q5cmZn+KCY1xkuXrLQ77V3ePzYvvp/DugCzAUqAfTv'
    '2cGovUoWvL29mTl5JNmCszL346emeidPnaVjr2F8++X8KJYS7459nX+OndDHnC+wWlG1qhaz6YIMkxSL3d+ja4eWacL6RWdI/258'
    's2aDXmyqqFqwLQKtkIRYzKYHiqpdwhqIRYjK+XQ6Lu4pqtYC2AMEXb5yjdZdB9OmZRP6dmuHVq5UjJZUuhbKwBOgu8Vs+iOWU3tk'
    'Ag1Wt6ZVT820GwDvxbKL/UPSHR9gf880wB75/wKcOeu2D7DO20A3veCOIHjhooX9v/3Fym838vOvvxkFmMdAW5s1SIpEUbUBgD2v'
    '0cLZE6lcoazb+z8JD+fjz75m5tzFMWpFM/j4UKZUMSpqZShfpgQ5c2QjOCgrfn6ZuXX7Lrdu3+Hc+UscNh3lryNHuXDREuM5l69Y'
    'z8atu3h37Ou0frlxgrfLhYsW3hgzld2/HIx1Wz+/zFQoV5pKWmlKlyxG9mxBBAdlAby4dfsOobfucPLUGf4+coy/TMeiXXy6desO'
    'b42dwbffb+X9KaNjVSjpZM6cieWfzqRJ6z66djwY+EJRtedjWRBLnwKwLfVRK73cslmjNPWCealxPTKOna6bWpVQVE2zmE0m+d5I'
    'sPHjh8F89I3BvWI1H3135gKj/8dprJHH7wAVdMHzlUSYyOLKmDdfJTgoK5Nm2NPDYvo3hK793mTl5x/iZ8hf6Ovry+KPptG4VU+u'
    'XL0OoABrFFWrF0NAEiH5xm9moIVebm3IB50WKFa0EFUqluOPw/8AZATaYg2QISQ9e4AO0gyCkxD8t6JqzYFvgdzh4RGsWruJVWs3'
    'kT1bMJW00uTKmYM+3dpSoXxph33LlC7uLAA3s5hN29w4rdtpkOwSp6Of7TOKqmWwmE1PoplXM2BLp+nj4+1W1FsPTaDrR3NdLrl9'
    '565RS3jPYjZdduOWBxjn0VbNXnC50bJv1jHvky8IDb0dnenqdaCnxWzalILfg/kx5N7u2qFlFBewmLh67QY9Xx3J73+5Djru5eVF'
    '3VpVeaX5CzR7sb5HSrajx0/y/aadrNuwjdNnXesRbtwMZdAb4/l53yGmjnvT4ZssPmzZsYdho97l1q3ok3pkzOhLk0bP0aLp87xQ'
    'vy6ZMmV069gREREc+O0w323cwXebdroUhvcf+ouGL3fjg2nvuC3cZ88WzJzp79Cm2xB9Aaa+bSwvTMgxk1ZMoKsBeQCCg7LyXN3q'
    'aerlkiUwgEb16xirXpZXboLSF8gF1jQuXZ1Mhp15Eh7Ojl37jFW9LWbTRSC//kzly5vbLZOppGRQ3y5MG/+mQ93B3/+m9+BRRk02'
    'AHly52TR3CnGgAq1sGq3hZTHS9g0FcWKFqJ8mRJp7gZbt3B4cXaWLheEFCcE78Vq/bTZ+cP+xz37Wbl2ozHK69OXb/d2zoKjuzlA'
    '7QJwaKh75qMF8+elYP68RgG1WgybexQAyyoAexQEyy4Au+P/e/b8JWMxVkdrRdWCgOF6+Y0hvaNN5/jlyu84f+GyK+H3CdYUaGUt'
    'ZtOGFD4EP9DbPE/unIwbOcTtHUP+O0XTtn1dCr/e3t60aPo8P/6wnDVfzKNL+xYeW5iWKVWMka/3Z9/2VSyeNyXKIpCRb9ZsoFWX'
    'QS5d1Dxl/qIv6fnqyGiF38AAfwb17cJvu9bx6Yfv0vzFBm4Lv3rb1K5RmekT3+KPPeuZMHoouXPliLLdw4ePGPTGeI9M8OvUrOIc'
    'hHaKomoJmtw4rQjAdq/pRvXrJLvZaWLQ5PnnXN6vED9swYPsfoWD+3eNNYrembMXjNrfSxaz6Sfbb7uvbIF8eVLk/fbq2pYRQ/s6'
    '1P308wFGT4yaEaJmtYpMemeYsWqAzdRNSFnYTV5aNm2UJm+wZdNGRjPKZ2xab0EQUpYQfMliNjXFmkpvGeBg+7ll589RfAKDg7I6'
    'x6kY7akA7K4PMFjNoA3E5AfsUQAsgIAA9zTAcfP/9dj8eThW89EYtb8nT53F9M9xY1U4sB14ByhkMZu6pvTI5oqqPQfYA1+8N3mk'
    '225Av/15hJc79OfchUtR/lapQhl2fv8Fn374LmVKFYu/wOXtTfMmDdm27nMWfzSVvIpree6w6SgtOg5wGazUXSbN+IjJ7813+Tcv'
    'Ly+6tG/Bb7vXMW7kEJdCq6f4+WVmYO9OHPppLa8P6uVSDntvziLefGea28ccO3IIefPk1ovZMMTpEQH4KbWNAzYtUrmigx9DLZvZ'
    'txB/igKFwBotsFOb5m5NYgbyKqr2m6Jq1zBEAK1epUKKveERr/WhZ5c2DnVfrvyO5S5Sm/Tq2pa2LZsYqz61RVkUUg52k5ea1Sum'
    'yRvMlTM7xdXCetEXm5+9IAgpUhD+w2I29bSYTXkA+8fLlavXdVcGBwb07oSvr13xW9edwIsWs+k2Vr9U7obdi2LFFL0A7HYgLEMA'
    'LDcFYPeDYNn9f0sWL5rg/r/O2t/XB/eKVvu7fuMOY3G7xWzKYDGbGlvMpqkWs+lSKhly9rg4LZs1onHDZ9zayXz6HN36j+DWbcd0'
    'Rr6+vowbOYSNqxYniODriuYvNuDnrSto1Tz6hYkOvYZ7FBxLZ+7HX7Bg8Vcu/5Y7Vw7WfDGP96eMTpRYSZkyZWTk6/3Zsu5zypYu'
    'HuXvX636nvfmuJdhM0tgAO9Netvhk1RRteIJda1pJQiWpv+oUK50mnyhFCtaiAB/P8Lu3QeraU4hbJEXhXhht4cqUayIW+YfBfLn'
    'wdfX1/jCdVhSLpg/L4P6pmwrzanj3uBm6C2+M7z8xkyaTZlSxY1Rx63bjn+TfQf/1FcjFeBjrH6YQjKjqJovNr9zgErlo18APHnq'
    'rO7T7THnHM3vnANR2MsPHz3i14N/xukcXl5exrznUahcsSwnTp7WizWA/TICBCHFC8NHFVVbBPQD2Lx9T5SULXmVXLRr1YSvV/+g'
    'V40Cfnbj8DeB3AA3Q2+7pcmq6+hvW1dRNV9b2iBnDAGw3DOB9vX1xTdDBj1lUMYYjl3fLgnXrOLWsc96EAEaGIZB+/tK8+h9L9dv'
    '2G4spro0XoqqNcEagwVfX1/+99Ygt/a7cTOUzn1ej2I9kDVLIJ8vmO5sKZAoBAb48/EHk6haqRzjpnwYxTrixMnTjJ86lw9n/M/t'
    'Yx49fpJpsz92/Q6tUJZlH7+XIBrf2ChfpgQbVn1Kv6H/Y6ejyyCz5y+hcKF8dGjdLNbjvNCgLnVrVeWX/b/rMut4DIHd0rUAbAtU'
    'oIJVM1e+bNrzf3t6byU58Nthvaq0CMAJgj3p4L2n+QdjfsllyMBzdatHeaizZwumZbNGjHitT5xyziX1ePpo5jjOnrvIn3//C8Dj'
    'x4/pM3g02777HCVXTocXwofT/0f7nkP1CbqNompdLWbTlzJ8kp3y2DQJRQsXICgoS7Qbzv34C1au3ZgQ5zzuVL4A3AP8r1y9zitd'
    'BsXpoBl8fDh/bG+0f69SoSyr1tpjsFSTrheEVMP6pwLwbpdCypD+3Vjx7UYiIiLAGu29osVsOhzLca8/FYBvufVhny+vQpFC+fVg'
    'RP5YF9N+cbGpxxpgAH//zEaNYqBNSI9WAK7rpgDsrgm0ompZcVP7+8+xE8ZFxTvAxlQ4tt7Sf3Tt0NLo4x0tkZGR9B82NkpAKiVX'
    'TlYu/ZDSJdUkvYF+PTqQI3s2XntrIuHhjuvLuXJm90wmyp3DZeqhurWq8sUnM2MN8JqQ+Pv58cXHM3lr7HTj4hYAI96ZTtnSJdDK'
    'loz1OKPfGEjz9v30YkdF1cZYzKZz8f4OTgMTax7AB6y+JP5+fqRV8j21hQdrwCUh/tijPtx3UwAGmD9rPN+v+ITvV3zCtnWf88ee'
    '9fx7cDPTxr9JjuzBqeLGfX19+eyjqWTP9vR6LVev0XfIGJ6Ehzts+2ydavTq6mA2PU9RtQIyfJIdex8UK1o4Kc73D+AQycZiNoUD'
    '0xP7xAYTaIf7FgQhxbPTJmBx8tRZ/jNHXbtXixSk2Yv1jVWj3DiuwQ/YfVNRN/2AnwbBCvREAI45EJaz/2/tGpXdOq4HOYCHY/WX'
    'RC1SMBbtr4P583cWs+l+ahpUiqpVBBqCNVL34L5d3NrvixXr2fvrb1GEtS8Xv5/kwq9O65cbM2Pi21HqY0oh5gpX21coXzrJhV8d'
    'Hx9vZr07ihefd/RqePzkCW+MnhLlW9MV1SqXN1pKZACGJsS1pQUB2C4VBmVNO7kvXRHkaK+vyDs1+QTg4KCs1KhagRpVK1ChfGny'
    '5U2d3ZEvr8IncyY7rBAf+sPEnPmfR9l27FuDUYvY85EHA5/J8El27Kp6DxdejgO7Pfi3DZgG1LWYTVEeFIvZNBnoijUNiifH3ePu'
    'BefIns3lfQuCkLKxmE0PgS16efP23S63Gzqwh7HYTlG12Bwwn6ZCuul+ICwns+P60Wxm0AC7n9HBjVRIHvv/RkREcO6CQ9aj09EI'
    'hG5rf60CsIP58zepcGgN1H80b9KQAvljDz568ZKFyYZ0kGC1iFv4wUS3tJGJSdcOLRMli8PYtwYni/AbpX3LlXKoN/0bwsJofJWd'
    'ebWPg1thb0XVMsb3utKCD3DAUwExS5p+iQQ73p8/QsIKwA8epMsGeLZONUa9PoAps56mWJuzYCmNGz7jEK7fzy8z82aOo0XHAbqZ'
    'TmNF1TpYzKaVMoySDbvNX/ZsHpndT7eYTUsT+CP3K6wpM9zG5sLiVvSa7Nkd7i+XdL0gpCrWY4vUu2nbbl4b0D3KBlrZkjR4tiY/'
    '/XwArJZ9b2PIZRuTAByPSNB1FFXLZBPS4y8AO27rSnVcPxpBPFouXb5qjDly2WI23Ytm02EYtL+tX44+J/zvfx0xRj6+gTXyc6pB'
    'UbVMGHKS93IK7BmtMPjunCjpnvr1aB9FQ5lc2OL8JPAx7yX7ffn7+fHJnMk0aN6Vhw8f2etnzfuMNi1ejFWJ1Kh+HQrkz8N560JQ'
    'dqzpYL+Nl2CeBiZVe+hAv8xpOzNGHHPlCW6On9jSH6VlhvTvRr26dqssnoSHM+StSTx65CibVK1UngG9OhmrZimqJosxyYddfRCU'
    'NW0vAGYLchCAs0vXC0KqYiO2xa6/TEe5ZLnqciMnLXAPRdXyJrQAnCd3TooVLWT/dARqutjMEATLfRNoNzTAdgE4If1/bdrf1/Vy'
    'bNrfdT84yLvfRhOsKyXTVH//FS6Yn5rVYs+AcPT4STY5WR8UyJ+Hka/3l6czCVCLFGTEa30c6h4+fMR8N7TAXl5etG/V1FjVNb7X'
    'kxYE4EeJuXKSknBatbotj1OCYF81yZgxY7ptBC8vL2ZPHeOw0h3y3ymmf/BJlG3ffK2PMUhWAWCMDKNkw661cF6sSGs8eOigoHkg'
    'XS8IqQeL2XQL2AXWIERbd7oO8ly7RmVjJoJMRqEuJgHYExNoiKJ9deUHbMgDnDAm0Ins/2vX/hYtXCBG7W9ERAQ/bP7RWJUazZ9b'
    '6j9av9zYLV/ZDxZ8HiVA1LTxI9J07KCUxqt9u1CqhKOf9VervufqtRux7tumpcOYbmx7nuJMWlB5hek/bt26k6YHjlOuslB5lBKE'
    'TE8F4PStVM+fT2H8qNd4a+wMe93HS77hxeefdVhdDfD3Y+zIwQwZMVGvGqGo2hKL2WSW4ZTkPP0ADPXoA3CMomp9PRS0DwEzLGaT'
    'q6imKKrWHXiFRDJPdvrAvSZdLwipjvXACwBbtu+hZ+fWLjcaOrAH3QfYg/sOVFRtqsVsCo1p/rvp2fxH3ZpVWL5ivV6sD0x02iRO'
    'QbCcTKCdNcAe+/9aBeCYNcBRtb+9Y9T+7jvwB5ar9in0EtZ4DKkGRdW8sWqAAWjSKHbzZfPpc2zY8pNDXYXypXmhQV15KpOQDD4+'
    'DB/Uk1dfH2eve/DgIZ8uXck7I16Ncd9iRQtRXC2sB9HzxxoAbVNcryUtaIAtTwXEtC0A33a8PxGAEwb7ClKmjGJV3q1jK56t8zTD'
    'TEREBG+Pey9KpL42LV6kehXNuIjwgQylZOHaUwHRoymhBNbcie7+awiMBPa5WnVVVG0CsAxo5eFx3f76cLq/69L1gpAqBeBIgF/2'
    '/87tO3ddbvRCg7rGaLxZgCHRTQtPBWDPjOKcNMC1XcxrcfIB9vfLHJMAXD+a88eIGzmAh2LQ/rZp8WLMnbDRIfrzKovZFJHKxlF5'
    'bAutuXJmd4hVEh1r1m/RU2zZGf5qT3kik4EWLz1P0cKOiRzWfLfFZfomZxo3fMZYbBif60grAvBjXQCObkJNCxgCFgBckccoQbD7'
    'EjpF2U63fDD1HQeToOMnzCz7aq3DNl5eXkwd9ybe3vYppIWiai9K6yWfAGy5kiRK0dI2Idco/PpgyMWYWDj5DIoGWBBS28ea2XQR'
    'qyUJj588YefuX11u5+XlxZD+3RwEvGhiTcRZA5w7Vw5jarVMQO3oBGDPfID93RKA63ogAMdkAq2oWhaM2t9BMfv+Pn7yxFkTuiIV'
    'DiX7wmmt6pXcMn9ev9ExxleB/Hl46YXn5KFMBnx8vOnbvb3j+/3yFQ7+/nes+9aqXsnlOIgLqd4E2mI2hSuq9h9QJjIyEtM/x50j'
    '/KUJIiIi+Ofof8aqw/IYJQj2NFrumiOldQrkz8Pg/l2Z+eEie917cxfRukVjsgU/DUSklStFl/YtjGZksxVV01LhanJq5l/9x5F/'
    'Q4iIiDAuSjgw7NUedGnfIk4n+WbND3yzZoNedM4VkR9bVPrcuXKweN7URLnRv48cc3nfgiCkKtZj84PdvH03rzR/weVGrZq/wIwP'
    'PtUX/nMBfYB50QnAnvoAAzxTq6oxJ3F9wCgZPjWB9igKtIM/aYBBUHXw/3X6kI9FAI7RBHoYtoX8IoXy07plzOvQu/ceIPSWXVt+'
    'ymI27U+FY8getKxG1Qqxbmz65zjm0+cc6lq89LzHOXaFhKP5Sw0YO2WOg1b+u007Yg1mZrA8BKiiqFoGi9n0JF0KwPq3EVAG4PCR'
    'Y2lSAD556iz37tuDfJ23mE1X5RFKEOz+ih7mUU3TDOrTmS9Xfsely1ZDg1u37jDjg0+ZPtFR0Tf6jQF8t3GHbnlRFmhP6lxRTpVY'
    'zKZLiqpdAPKH3bvPf+YzlCxe1OW2apGCxjzOHrFn3yFj0VnCtpczZczo1gdJXPjzsIPMe0B6XxBSrQA8FeDH3b/y6NFjl/E3Mvj4'
    'MLhfF0ZNmKVXjVBU7WOnaMVx1gCDNR3S0q/t1k0NgPGGPyd0HmAH/99cOd0LZB927z7XrtvDLjwALhqEagft7xuDe5PBxyfmxt/g'
    'YP6cWlMYltN/aGVLxbrx7l8ORqlr8dLz8iQmI0qunNSqXol9B/54+p3xy6FY98sWHET+fAoXLloAMmJ15zoal2vwTiNtuU//8cfh'
    'tKkY+PNvh/79Ux6fhBeARQP8FD+/zIx5c6BD3fKV6/n3mIMVAtmzBdO/V0dj1ThbgAoh6Tj0dJ5Im/NfREQEf5kc5sCD0u2CkPqw'
    'mE1HgeNgzWzx877oP3o7tX3ZKCgWAjo7bWIXgENDPU+M4RSFuaaiakbpNW5BsKI3ga5vl4Tj7v972mI2GR0lh+KB9vfBg4ds2bHH'
    'WJVaF6vtTr8lihWJdePDjtZDZM0SSEWttDyMycxzdao7lE+eOhslR7MrSjku8peJ6/nTyoeq3Wzlpz2/8uDBwzQ3UDZv32Us7pVH'
    'J8GwJwM0pPYRgLYtm1CpwtO5JTw8gvHTPoyyXf+eHQgKymKcjDpK6yUpdke6bTvT5tSw78AfxvgOlyxm0xnpdkFItXxn/7ZxFMgc'
    'yJQpI/17djBWva2ompdBmH4E3AVr7vo7d8M8uoicObIZU7JkxNGnMG4a4AC/WAVgz/x/HcyfT9m/V6za3zf08uuDe8Wq/d2x6xej'
    'gHHUYjalOlc6RdWy6+2aJTDALcu9wyZHAVgrV0rMn1MAzsHLIiMjOfJvSKz7FXEMoFUoXQvAFrPJBJwBq7nIjt370tQgCbt3nx/3'
    'OLhpfCuPToJRzP5QFcovrWHAy8uLCaOGOtT9vO83Dvz2l0Nd1iyBDIiqBfaRFkwy7DZ8O3bv8/gjMDXw7fdbjcXV0uWCkKpZr//Y'
    'uvPnKNF5jfTs0oasWexyZFkM+V9txNMM2kEYre9KAPYsCFZUATh+/r/RBsBy0P62adkk1mOt+8EhEFRq1f7m1X/kzpXDre/ns+cv'
    'Ogpe5UrJE5gCqOgievfR4//FvgjiqKzKm64FYGeh8DvHEO+pnu0/7uXhw0d68U+L2XRSHp3EEIALSGs4Uat6pSgv61nzPouyXb8e'
    'DlrgUkAnab2kwWI2/Qf8DvDw4SM2b9udpu7v0aPHbNy6y1j1tfS6IKRq9gOXAa5eu8Hvf/0T7YZZAgPo2cUhX/Bop02epkK6GTc/'
    'YAMNbAKrD7bAft7e3vj5ZXb7eMYMCjwNghUn/1+rABw1AFaUyM9uaH/vht1zVg6lVgHY7rbmTju6GhP58uaWJzAFkCN7ML6+jv7/'
    'N9xwZXDq9zh3ZloSgJfpP7bs+NkevCct8LljChrRfiQQiqoFAAqAr68vefPkkkZxwfBBPR3KP+/7LUq4+iyBAbza28E9a6xogZMU'
    '+8fMsm/WpakbW/PdFqP580mL2SQBsAQhFWPzY/1eL2/eHvOiXf+eHcmUKaNerKGomjH/53VPPp6dqVOjstEctrrtu8Cg/fX36HjR'
    'mEDXt5/PA/NnqwDsUgP8GpADoHBB97S/m7btNipS/rCYTSGpdPjYO8TfUdvuktDbd6LUBWWVlJcpheCnihMAbt2K/Rl2yrXtF9dz'
    'pxkB2GI2/Y0tGNbjx4+Zv+irNHFfB3//22hy+tAo6Avxxm4HU7hgvmjTx6R36j9Tk4qaY5yB2R8tibJd3x7tCX6aS7kk0FpaL8n4'
    'EmuEUH7/64hz1OZUy+MnT5izYKmx6lPpakFIE6x3VwDOmSMbndq+bKwa7UoAjosJdLbgIMqUshuC+WL1A876VKAN8Oh4/q6DYNkF'
    '4LqeCsBnHTXAiqoF4uD72zNW7S9EyYObmjM1ZLL/cBE93BlXApUnJu1C4mJwb4h2wcKZzJkzORTTvQCsf5fbvwZXfcfVazdS/Q19'
    '+LGDvLvMlkheSBgq6T8ML0DBBcMG9nAo79p7gN//OuJQFxjgTz/HgCVDpeWSBovZdBmw26a/78JMPQEZqqjaf/o/YFdinWjltxuN'
    '/lvXgPnS24KQJtgJ3AY4deY8If+dinHjwf26GAW9RoqqVYsiAMfBBNoqlEYxg45TACyI6gMcH//fyMhIPQ+yXQDGSfvbttVLsR7n'
    'Zugt9uy1B86PJPWmP9Kv3218XCwOPHr0SJ6+FMJDp77wcUMRFRHhMAQiRAC2sg44AtZw74n8EZjoHPjtL3busvtshAPvyeOSOAJw'
    '+TIlpTVi4KUXnouSbsBJMwdA946tjD4dzyiqVklaL8mYDjyyzh2H2bHrl8Q6TzasvvP6v8KJcZK7YfeYPf9zY9V7FrMpTLpZEFI/'
    'tgjOm/Xy5u17Yty+YP68tGr+grFqVBQBODRuArCTWbKDAOypttCFCXSc/X8vX7lmNFu+avv/Tb3CXe3vD1t+4kl4uF7cZzGbzqbi'
    'ofPALjw9jF2QDcqaJUrdracuNUIyc+uWo8bXYEXortD8QARg64QaAbyjl5d9sy5KxNrUwv37Dxg+aoqxaoUEv0pwKuo/ypUpLq0R'
    'A15eXvTq0sahbufuX50DdJArZ3ZaNnVIMP+atF6SzX/nAbtt+tvjZrqVUy+lMn7qh1y8ZNGLVxDtryCkNdbrPzZtjz1432sDuhn9'
    'dV9RVK0UDj7AcRSAa1Q2ukBVBewpITzXADtsH0A8/H/PRvX/9Vj7C7B+g4P58zepfMzYpVd3Mh4EZQ2MUhdXSwEhYXn85EmUb5Ss'
    'LvorygBw7Pc4L4qnOadHi9n0vT6pRkZG8saYaW6tEqU0psxayKkz5+3PK/CWPC4Jhy2XoEEAFg1wbLRt1cQhGmZERATLvo4acKlP'
    '93bGYmdF1XJI6yUZY7FpCi5esjB5xkcJctB+3duzf+eaWP+t+2pBgpzvxz37+WrV9w7fvhaz6Z50ryCkKTZhs1o5bDoaa/DSUiVU'
    'Gjd8xvj9OpIEMIEOCspCudL2RfAMQFO94KkG2ClAj6MAXKOyR8dyCoB1BYP2d/gg97S/l69cY/+hv/RiOKk/kKp9kLjj5pg9W3CU'
    '+C6xmdsLScOJ/04TGelo0Z4je7bYB4Bjv1tEAHZkEBAKcPLUWSbOmJeqLv7HPfv5bLnDHDXUYjZdksclQSkHBIFVa5lXkQjQsZE1'
    'SyCtmjVyqPtmzYYoC0yVK5SlSsVyejEz0E9aL2mwmE3XMGjdl32zjrU/bIv3cYOCslCkUP5Y/xXInyfe5zp99gJDRkw0Vq2ymE2r'
    'pHcFIc3NV7eBn/Tylh17Yt1n6MDuxmJXDFGBb8YhCrRdOHXUzja3S7AeaoC9vb2NQXp8gNp6obaHAvBZRwur+ti0v4UK5KPdK+5p'
    'f7/ftNOYZ/lHi9mU2lOkXDIK984ClDOZM2dCLVLQoc70b4g8fCmAIy76oXyZErHud9ly1eV4EAHYOqlewrBStmT5Gj75PHUEvTts'
    'Okq/18YYH+ofLGbTl/KoJDj2ZeSaVStKa7hJ906vOJRvht5yji4JRNECD5KUSEk6/60E7LnTho96l9/+PJIqrv3W7bt07fcmN26G'
    '2t91wGDpVUFIs6zXf8TmBwxQtVJ5o7DqC/TSC3E1gYYo+YDtuUXjEjHYKRBWBoASxYp45P8LUTTAdmdWd/L+6qxzXABdkdoHi8Vs'
    'uoM1ICIPHjzk4qXY5fkK5Uo5lE+eOmNMrSckE3/8/a9D2cfHm7KlYndH/M98xlg0iwBsQFG1F3DSOk2YNpfvNu5I0dd9+uwFuvR7'
    'k7B7943V1RRVe8VmsiskggBco5oIwO5SuULZKCt0S778Nsp2LV5qaHzZF8Swoi4kCb2AfwAePXpMj4FvcfR4yg4hcOduGN0HjDC+'
    '3O4DLW1abUEQ0ibfYYvsu+/AH9y6Hbtg4qQFrqX/iI9vZ63qlVymQgz0MA+wVQCOuo+n6Y+sAvCFKHWeaH/PnLvAn0+FjEcYFkZT'
    'OUf1H8fdMGeuUL60Qzk8PILtP/0iT14yEhkZyVYni48SxYo4pzhyyYmTp43Ff0UAtgq+9RVV2wtsM06KXl5ePFu7msfBDJKaR48e'
    '8Vyd6s4re3ltk9afiqqJEJEIAnDNqhVS7U0YTJuSDKd8jBw2HTW+ZAHw9fWlS/sWxqpuMuSSDptp4cvY/IGv3wilVZdXOfSHKUVe'
    '742bobTuOpgDvx22vx+BHhaz6aD0piCk6bnqEnAQ4El4uFvR6+s/UxPNSasHcY8CDVYXn/Jlo8YCiZMG2DESNOB5ACyAM2ejZr10'
    '1/cXYP0GB6XPFovZFJpGho39RXb4yNFYN25Uv06Uug1bfpSHLxn57c8jXHI0Zeb5enVi3e/CRQvXrt/Ui7eBOEc0TxMCsKJqRRRV'
    'W4PVl6SuXp8pU0Z6dW3L3q0rWLVsLs/Xr5Oi76Nk8aIsmD2RQ7vWMqhvF2czmorAD4qqbVFUrYw8PvEbL9hSt/j7+VGubOoMgHX7'
    'zl1+3PNrkp+3+UsNoqyUr1q3Ocp27RwjVDZXVC1IRl+SfliesgnBt8CabqB9z6EpzhLmWIiZlzsMwPTPcaPwO8xiNq2WXhSEdMF6'
    '/Yc7ZtAAwxy1wIA1ddrjJ0/ifBHPOJpB24TZuGiAowrAnvr/PnjwkCvXrjvUFcyf123tL+DsnrQiDY0X+4fPod//jnXj4mphypQq'
    '5lD34579RkFKSGJWrdsUpa7FSw1j3e/gHw79vd9iNkXG9RpStQCsqFpGRdUmYjWHsOdoyZjRl97d2nLgx2+ZNv5NihUtlKruK2+e'
    '3IwbOYRDu9YyuF9X/P0cJtMXgb8VVftQUbVAeYzixIv2l1LNym6vpqY0vlz5HTdu3k765y5XTmo4ac2/37TDmGcQgGJFC1Gpgn2t'
    'JhPQToZekgvBB4B62CIl3r//gAHDx/L66Cncu38/2a/vq1Xf06RNb06esi/ihgO9LWbTPOk9QUg32NMJ/Lj7V7cydzRtXN/lt11o'
    'PAJhuTJTDgyIvwl0XPx/z56/GCXA0+uDe+GbIYNb+x8/YTa6vdwDvk9D42Wv/uPAb4d5/PhxrDu0cEzPyMOHj1j8hcRWTA6uXL3O'
    'yrUbHeoK5s9LRTd0e3t//c1YjJcde6oVgBVVqwz8DozDGmkWLy8v2r/yEgd2rmHquDfJkztnqh4k2bMFM/btwRzatZbe3doaBbUM'
    'wFDApKhaA3mcPKaJ/qPhs7VS5Q08CQ/ns+WryZk9OFnO75Trl+s3Qvl5329RtmvX0mG1uqsMvWQRgg9jMPkHa/Tunbt+Tdbrevzk'
    'CZ98voIHDx46DBmL2bRUek0Q0tUcdRw4DnDv/n327DsU+8ertzeD+0V9pcTHDLpGtYr4+Dh+FsfFBNrfP3OsgnVsOAXA8lz762j+'
    '/IPFbApLQ+PlNHACIOzeffYd/DPWfdq3ahpl8eDzL9dEyUMrJD6ffL6CR48cFy06tYvdwzMyMpIdP+0zVm1PVwKwomreiqqNBQ4A'
    '5fX6yhXKsnH1Iua+N468eXKnqcGSI3swU8e9yc4fvqBe3RrGPxUBdiqqNk9RtczyWLk1fjIAdjuL+s/WTJX3sfa7rVy4aKFk8aLJ'
    'cv5mL0Y1g173w9aognKzRsaFm+cUVSsoozBZPhj+A37Wy40bPsPLbpgbJSa+GTLwwbQxztWSoFEQ0id2LfDm7bvd2qFdqyZRUhjG'
    'RwDOEhhAhXKOAZMSQgNcJwECYA0f1NNt7S+kafNnnY1Px0vsZvP58ym0adnEoe7W7bvMmrtYnrwk5NSZ885pXgkM8KdPt/ax7vvH'
    '4X+wXLXHxLxqkwPThwCsqFp2YDMwCWv4e/z9/Jg+YQSb1iw25h5Nk5QqobJy6Yd8+uG7ZM8WrFd7AUOAX2y+rULM1AaygnVFNbWZ'
    'x4PVN2jaB59QIH+eBMm7Ghdy58pBreqVHOo2bdvtrM0jZ45s1Hu6yOAFdJEhmCxzZ13gWbCmGhj7dsrILFS1UnmaNa5vrJogvSUI'
    '6ZL1+o+tO392K8Cjr68vA/t0dqiLr1uQUzqkhEiD5LH/LzgGwCqYPy/tWzd1e9/DpqOcOnPeLufZvpvT7ILJdxt3uOX7PXRg9yga'
    '/kXLVvLX30fl6UsiRvxvepTvxJ5d2hCUNXaPztXrtxiL31nMpnhFgU01ArDB5LmxXlezWiV+3LCcnl3a4OWVfrIEtWj6PHs2f03T'
    'xvWM1VWA3xVVe1EesRhppf9o+FzqNH/+eMk3XLp8hRYvPZ+s1/Hi8886lO+G3XMZwbOt46qrmEEnD1P0H+1aNaVEsSIp5sLeHt7P'
    'OH+3tM31giCkLw4CF8HqUuNuxPpuHVuSLfhpfMX4aIAhqrY2TkGwDPvExf8XrD7AOp5rfx3Mn9dZzKaHaXC8/Ayc1vt82497Y91B'
    'LVKQto5uWYSHRzB89LvO6UeFROCzL1bzy/7fHeqyZglkYO9Ose778OEj1m9wsGpYHt/rSRUCsKJqTbE6vRcBq6/viNf6sO6r+RQp'
    'lD9dDqScObKxZP503p8ymowZffXq7MAmRdUGyqMWLa31Hy85LiCkCs6cu8C8T77Ay8uLzu1eTtZraeDCfHzdD1FdMpo8/6xxRbyc'
    'omqlZBgm6fxZFWsgLHx9fRnxWp8UdX2lSqjO5thDpdcEIX1hi+ZqD9S0ZYd70aD9/fzo071dggnANatVdAiMGTcf4Kca4Lj4/+rv'
    'eoAC+fN4pP2NjIx0FoC/ScPj5QujcOUOE8cMjbIgcSzETP9h/yM8PEIexETix92/Mm7qnCj1E0YPJWeObLHu/+33Wwm9ZbfuMGNw'
    '6UqzArCial2xJkr3BwjKGsjyT2cyYmhfl0nL0xtd2rfghxWfkD+fYuzThYqqTZBHzqUgUEQfR3VdpDxwxZPwcA79YWLpV98y/YNP'
    'OGxKHnOZJ+HhDHpjAmH37tOscX2Kq4WTtT1LFi9KvryKQ92uvQeiRGT088tMg+dqG6teltGYpNhzMLd+uXGymc3HxBDHYDavKKqW'
    'SbpNENId6/Ufm7btdnunvt3b2RdZb9yMnwAc4O9nzF5AYGD80iDVibMAbNUAD3/VM+3vwd8Pc+nyFb14FdiZhsfLJ8BjgH0H/sD0'
    'b0isOwQHZWXahBFR6nfu2sfI8e+5ZXoveMaff/9Lv6HvRFlgeKZ2NbcUOZGRkXy61MGN/aP4pD9KFQKwompDsK7wZAAoUig/W9Z+'
    'TqP6dWVEGaiolWHHd8uoXkUzVo9XVG2+ompe0kJ27NrfF59/NtaXyvUboUya8RFarWa83KE/oybMYs6Cpfyw5adkufiZHy7i97+O'
    '4OvryztvDUoRDVr/GYegbITdu8+vh/6Ksl3jhg5BiJvLUEyyOdQH6KiX23sQRTQpqVC+tNEfPwhDqjJBENINP2LLW37m3AWOhZjd'
    '2ik4KCvdOrYC4q8Bhqd+wN7e3vhl9jy+qFEDHBf/36vXbnD//gMK5M9DhzbNPNrXyQprtcVsCk+rg8ViNl0E7LmMPpi/xK39mr/Y'
    'gHator4Lv1z5HX1fG8P9+w/kSUwgNm/fQ+uug6OYmAcHZWX21NFuHWPjtl3GueAO8FlCXFuKFYAVVesLzMUaOIfyZUrww8pPKVq4'
    'gIwoF2QLDmL1snnOgsYg4ANpHTtt9R/NXow5e9S332+ldqN2LFj8VZQX6l/JoAFevmI9Hy5cBsCwV3ukmOeggYs0Ujt37YtS93y9'
    '2kaLjbqKqmWT4Zg0siWggDV/c1w+xpKKVs0aGYuNpOsEIX1hMZseYwjYtHmH+1rgAb074evrmyACsK61DQzwj1N8GV0DHFf/37hq'
    'f5+Eh/PDlh+NVSvSwbCZDkSA1Wrg7yPH3Npp9tTRLrXzm7btplWXQcYgYkIcCA+P4MOFy+gzZHSUBYWMGX1Z9vF7FCqQL9bjRERE'
    'MPNDh0jd8y1m0+2EuMYUKQArqtYRq2mDF0Ct6pVY9/XCOE0k6YnMmTPx+YIZzv4iwxRVm5Le20ZRtepASf2lVv+Z6NMfTX1/IYPf'
    'nMDtO3dd/j3kv6TN1LL2h22MHD8TsGr7h73aI8W063N1qkdxRdjhQgDOkT2YKhXL6sUMGHIxC4lKdf1HrRqVUrTbSI1qFY3FatJ1'
    'gpAuWW8XgLfvcXunvEou2rVqEu8o0AA1qlTA19c3TgGwrAKwdb/4+P/mz6d4rP3d++tvXL8RqhfPY42dk9YXTY5g0AKPnfKhW/v5'
    '+vqydOEMSpdUo/ztsOko9Zt1Ye7HX7gVXVpw5O8jx2jSuhfTZn8cxaTcy8uL+bMmUNPxfR8tX676nuMn7Nrf28DMhLrOFPc1pKha'
    'I6zRvbwBqlQsx1eLZ8cpEEF6xMfHmznT3qH1y42N1WMUVXs9nTeN3Q+yeZOGZMqU0eVGcz/+grkff2GsOofVdLq7XuGOw35CEB4e'
    'wfQPPmHwmxOIiIggKCgLi+a+69GKcGITFJSF8mVLOtSdPHXW5epp44YOUaPFDzhpsAuSlbQyKfpCK5Z3yL9ZyZazWxCE9IVd7Xv+'
    'wmWPdhzSvxu379yJ9wX4+WWmSsWycf7uDAiwaoDrxEMA9lT7C3D2/CVjcXtC+EmmEsZj8wU+8NtfrF7vXtanrFkCWbV0roPPt87D'
    'h4+Y+v5CXmjZg9/+PCJPpRvcvnOXdybP5qW2fVz6Y/v6+jJv5jjnoJfRcuNmKFNnLTRWzbSYTTcS6npT1AeGomrFsa7kZAAoW7o4'
    '33z2QZScakIsqxre3sydOY77Dx4YV1BnKqp2zGI2bU5v7WH7kLb7QbZrFb3yce+vvxmLd4DKwCvA+3rl8/XqJPo1/3PsBGPfncO+'
    'A39YH1QfHxbPneqWyUhSU72KFsXsaOfuffTt7pjY/IUGdZn6vn0ya6KoWgaL2STLq4mL3bG2VAk1RV9ocFBWcuXMztVrNwD8gByA'
    'RbpQENIVcX4nqEUKxlnodKZOjSrs/uVg3ARg2zdrreqV4rR/+JNwOnqo/XXBo/QyYCxmU4iiau8DowAmzfiIF59/lqxZYs8tmztX'
    'DtZ/tZAhIyayYWvU+C7HQsy83KE/TV+oR48urQnOmiVR7+XBw4TvtlNnzrttGh4XIiIi2bHrFz5bviZaF4RswUEsXTidmtXcfybe'
    'nbnAGPn5PxJQ+5uiBGBF1bJiDYGfDSBfXoWVn39IUFAWhDh0rI8Pn8x5l3Y9XuPAb4cBfIBvFFWrZTGbjqWz5mgC5NLHlQcvyHAg'
    'BGt6KQDy5M7Jq306JcpFPnr0mH0H/+Dr1T/ww+YfiYy0Lt56eXnx/tTRPFsnZVqFVqusRUlBsHNXVAG4TKliFMifR1/VzwbUxbDa'
    'LyQK2Z6+gLKm+IsNDsqqC8D6tYsALAiC23Tr0CpBjlO3VhX+OPxPHAVgf0oUK0LuXDnitH+r5i/g6+srnekZk4HOQKGr124w/YNP'
    'mDruTbd2zJw5E4vmTeHDhcuYPX8Jjx45ZrKIjIxk47ZdbNy2K1U2zMTp85L5G7E8H82a4FHa2t//OsI3azYYq15L6HzWKckEeglQ'
    'Rh+MyxbOEJ/feJIxoy9L5k83pj0JAtYrquafzprCHvyqbcsXYwxqkSN7sMP3uFH4LVIoPyuXfkj2bMEJclGffL6CcVPmMOiN8bTp'
    'NoTS1V6kY6/hfL9pp134BZj0zjA6tG6WYhu3WuXyUeoO/PY3T8KjBp98oYFDkDYJdJSEAnBQ1pS/mBiUNdDltQuCILiDK5/OuFC9'
    'SgWyZwuKmwAc4Bdn/1+wBs8SPMNiNt0DhuvlpV+t5Zf9v7u9v5eXF8MH9eSnDV+m6GCRqYksgQFMnzCC71d84pHwe//+A4aNfNf4'
    'HbzWYjZtSejrSxECsKJqvYE2evnD6f9DK1dKRk8CkCN7MMs+fg9/P7sZeSnSX2ToEvqPWrGYX3Rq93IUv5tCBfLxv7cGsWvjVwlm'
    'Rvrdxh2Mn/ohny5dydoftvHL/t+5d/9+lO0mvTOcfj06pOjGLZg/L0qunA519+7f58g/UX1AnqntkHu5njyhiY59FSI15Dd89NjB'
    '+vGRdJ8gCMlBpkwZqeeU5s9d/P38EswUW/BICF4HbNTfd4PfnGAMCuYWxYoWYt1XC5g7Y2yU7xrB/cWEti2b8PPWFfTs0sbj4Jvv'
    'TJ7Nf+YzevEukCgxjJJdAFZUrRhgD9vWu1tbWjYTxVBCUq50CaY7Jv7ur6haq3TUBCb9h1OKgCg8V6c6uzd/zdz3xjF76hh+2vAl'
    'B35cw5D+3cicOVOCXMy16zcZPfH9GLfx8fFm1ruj6N+zQ6poYJda4N8PR6lzWoCooahaZnlCExW7A82du2Ep/mJv3XIIYHNTuk8Q'
    'hOSiUf26cdovwN8vzv6/Qrzpg8115vKVawwdOdnBos5d2rduyq87VzHq9QHkVXJJq7qBb4YMNG/SkK1rl/DRrPHkye35AsL3m3by'
    '9eofjFWDLWbT2cS43mT1AVZUzQtYCgSC1exj3NtDZBQlAu1bN2XH7n18v2mnXrVIUbWfLWbT9XRw+58BAwDWbdjOiNf6kj+fEu3G'
    'apGCqEUKJtrFvDV2OjduhhqrTgFF9ULmzJlY8P5EmjZOPQrSqpXLR/GPOfDbXwzo1dGhLkf2YEoWL6qnksoE1ET8gBMT+0C7dj1l'
    'y5MRERFG/1+A69J9KY4O0gRCeiGuGR8yZ86UYAvmgmdYzCaLomrdgK2A185d+1iw+CsG9+vq8bH8/fwYPqgnQwZ049DvfydKgKrY'
    'KFQgr0fbBwYG8M2SOcnS9uXLlIiX6+qpM+cZ8b/pxqovLWbTF4l1vckdBKsn8AxYw2MvmD1RJo1EZOakkfz25xEuXrIA5ARmAH3T'
    'wYR4SFG1A0DNBw8eMm7KHD6bPy1Bjh0ZGcn2n36hccNn3Np+weKvnHMbnjcKv7lyZueLT2ZSuULZVNXGzqmQrALwYZfb1q5eyZhL'
    '+TkRgBOVE0BjgBMnT/NCg7op90JPnja6AVywmE23pPtSDoqqOSznp+Sc0slEMdt8LghC8n7zbVdU7T1gJFijCRfIlyfO1qUZfHxS'
    'jV+wb4YMNHi2Zqrrs+s3QunUezi379zVq04CgxLznMn2BlNULZtNAANgSL+uaC4+ooWEIygoCzMmvmWs6q2oWp10cvuvA5EAG7ft'
    'YvEXq+J9wGvXb9Kp9+vGBzZGfj34J1NmLXCuLqD/qFShDNvWfZ7qhF+AMiWLuZzQDH4cTwVgxxeJ+AEnLvYwpkePn0zRF/rH4X+N'
    'xYPSdSkOewqKIoXyu73ol5appDnkrv5QclcLQorhf8AesCoqhrw1yTnNpZBCuHf/Pl36vcHpsxf0qvtAB4vZdCcxz5ucS7hTsKWm'
    'KZg/L8Ne7SGjIAl4oUFdXnrhOb3oBSxUVC3NL+VbzKZfgcV6efzUD1n7w7Y4H+/Xg3/y/MvdOWE+TavmL8S6/YmTp+kzZAzh4a4D'
    'EXVu9zLfff0xefPkTpXtmytnducI2gDsP/RXlLpajgJwbUXVJN9D4vGn/uMXW07plMqWHQ6WEQek61IOiqo9C9hf0lPHvUmmTBnT'
    'fbtMfud1/PzsYQwqAsNktAhCivjmewK0BI4APH78mF6DRiVqPlzBcx4/fky/of/jr7+P6lXhNuH398Q+d7KsViqqVhzoZ5eEx70h'
    'ps9JufIw9g127z2kmxtWALoCX6SDW38N0IBa4eHWCIHnL1xmSP+ubpvzRUREMGfhUt6f9xnh4RFM/t9wMvj4xLjPuQuXaN9jqLPf'
    'LwB+fpmZMfFt2r/yUqpv3DKlikdZYf3tzyN07dDSoS5P7pwUKZRfX+3zB6oBv8qTmSgcwhpMKtvFSxaOnzAnWCTzhORm6C1+3O0w'
    'BNZI16UY4TcDsADrginNmzSkYb3a0jBAgfx5GPFaHya/N1+vmqCo2iqL2XROWidxuXf/Pleu3ki3958lMMDlorPgIASHKqrWBNgH'
    'FLpzN4zWXQez+KOp1H+mpjRQMnPnbhg9Xx3pnK7qVYvZ9ENSnD+5zHUm6+euV7eGmFIlMfnyKgzq14VZc+0K0YmKqq2wmE1pOu2I'
    'xWx6aIt+vQMoHxkZydT3F/Ljnl95f8poihUtFOP+V6/dYPCbE9iz7xBgNSnv3K5FjPuYT5+jU+/XuWS5GuVvWtmSLPxgEsXVwmmi'
    'fcuULBZFAP7naIjLbWvXqGw0d6krAnCijflwRdW2A+3BGmHxrWEpTwD+Zs0GHj+xp0D61WI2nZTeSzG8DpQHa3Tbyf8bLi1iYEDv'
    'Tqxev5ljIWawBvScC7wiLZO47PnlED1fHZlu779Hp1eYMeltGQixvwMv2ITgn4Ecd8Pu0a3fCN6fMpr2rZtKAyVXv1y9Rufeb/DP'
    'sRPG6gkWs2lRUl1Dkpu+KqpWAUMkydFvDJSRkAwM7N2J7NmC9WIRoH86mQwtwLPYfEPAaqb73EudGD5qCidOnna5395ff+P5Ft3t'
    'wi9A7y5tCfD3i/Zc+w/9RdO2fTlz7oJDvZeXFwN7d2LTmsVpRvgFKFMqqh/wsROnjIKNnaqVHNImVZUnMlFZrf/4atX3PAkPT1EX'
    'd+/+feYv+tJYtUS6LGWgqFpBYLxefmtYP0kJ4kQGHx/emzQSLy8vvaqVomovS8sIQor57juKNeDuaYDHT54wdORk3ho7Qw8KKyQR'
    '4eERrF6/mZfa9DUKv5HASIvZNDFJ5+5kuP93sJlSNWtcn0oVysiISAYCA/wZ9moPxk+1p2AeqajaJxaz6XE6mAxDFVV7HhgLjAEy'
    'hIdHsOLbDaz4dgM1q1XklZcb06heHfLlzc3s+Z8z+6MlREQ89d/NlCkjfbq3c3n8x0+e8NGny5n90ec8fuzYnLlyZufDGWNp+Fyt'
    'NNeupUtG1Sw+fvyYkP9OUa50CYd6p4B3leWJTFTsA/fylWuc+O+0y8WKZJPO12/h+o1QY9UP0mUphg+BALAucPXt0V5axAU1qlag'
    'c7uX+WrV93rVPEXVdlrMpnvSOklCGHA5HdxnVmyxcwSPv/uOKapWG9gIVAFYvmI9K9dupEv7lgwd2F0W9xJZ8F37w1Y+mP855tMO'
    'HiKPgT4Ws2l5Ul9TkgrAiqoVAdro5RFD+8qoSEZ6dWnD/EVfcuXqdbBGI+4ILE8P924LkDBeUbV1wHTgRf1vB347bE/hkyN7sPPH'
    'OQAdWzdzmSNw9y8HmTT9I2ezDgBqVqvEornvkjtXjjTZpkULF3BZf+TfkCgCcJlSxcng46NrI0soqhZoMZvuylOZ4HNudsDuoNi+'
    'ddMUJfwCvNykAbPmLjbmAJ4DdJLeS/ax0wybKa+XlxczJr4da7yD9MzYtwezZcce/X1RGKvmfKS0TJJgwhpYNa3zEomcGiaNf/dd'
    'VlStHvAl1gBZPHr0mM+/XMOXK9bzQsO6dGjdjIb1auObQQK6JwQnT51l1bpNrFq7yZUr4DWgi8Vs2pYc15bUPTwc8AFo8GzNFPch'
    'lt7ImNGXPt3aMW32x3rVm+lFADZMiH8BTRRVewYYapsU7eFNXQm/3t7eDOzT2V4+ffYCu37ez5crv+PI0RMuz9O3e3smjBmapj8g'
    'swUHkSUwgDt3w5wE4BN0aB117JUqoeoLBd5AJWCvPJUJzjwgD1iDj01+5/UUd4HZswXz/pTRdB9gT9HWUVG17yxm0wrpvmQTfv1s'
    'YweATm2bU6NqBWmYGAgOysr4UUMZ+vYkveoNRdWWW8ymI9I6iU4txHJEcO+b7y5WN4UGwESsLnE8fvKETdt2s2nbbnJkD+bb5fNd'
    'WrUBrNuwna07f5bGBD7+YFK0fxv85gS+/X6rqz/dAGYDcxM71VGKEIAVVQsE+uhlowAhJB89O7fmw4XL9IjQFRVVa2gxm35Mh5Pi'
    'XmCvomq5sAYMagbUB/yAW8AGoAuAX+ZMjJk4i+s3b3HZclXXoLt+wHx8mDZhBN06tkoX7Vi4YL4oiwCmf4+73LZ82ZJGTXllEYAT'
    'fM5tBdgn2venjCYoa2CKvNbGDZ+hS/sWRhPSBYqq/Wwxmy5ITyYL7wBFwbqw9b+3ROnkDu1feYlv1vzArwf/1L+vFiqq9pzFbIqU'
    '1hGEFPXN9xPwk80d7n+27z3Aqvi4GXor2n3/PfYf6zdsl0aMRQD+79RZ56rLwEfJLfgmuQBsEyoCweorWK9uDRk5KYCgoCx0bNuM'
    'JcvtWUd6Az+m1/awmE1XsZqMzldULTOgAFexJuauBxQIu3efn36OPU1pgL8fSxZMT1djvXDB/FEE4H+OniAyMtIYJAaACuVKsXLt'
    'Rr1YRZ7GBBV+cwB2045ObZvzfP06KfqaJ70znL2//q4HjcsGLFFUrYkID0k+dkoBdnX82LcHGwMmCrEwc/JIGjTvpsd/eMb2Tv1M'
    'WiZhyZUzOy80qJtu718sKBPsm28nsFNRtWLAf9IiifeKBybb3A9TBEkpAPfUf8SWOkZIWjq3a2EUgFsrqhZkMZtuycRoegCcMXwY'
    'tsYaQME5UsIt4Dpgt5fJFhzE15/NpnKFsumqzQoVzBel7s7dMC5eukL+fIpDfXnHQFgiACcs87Eu3pA3T24mjhmW4i84wN+Pue+N'
    '5ZUug/SAc42BwVhXjIWkHTsZAapX0ejUtrm0iAcUVwszuF8X5ixYqlfNsJn0X5PWSTiqVirP8k9nSUMICfW9d1JRtd1YFR1CwvND'
    'ShJ+k0wAtq2sPAvgmyEDrV9uLEMhBVG+TAnKlymha+78sKap+lRaJsoEeUhRtfxY0/YEYXXgtwC+WHPMAVZfsNVfzKN8mRLpro0K'
    'uxCAwZoP2ZUA7OXlRWRkJEBZRdUyWcymhzLS4j3ftsGQau79KaPJmiUwVVx7zWoVGdS3Cx99ag9F8J6iatstZtNx6dkkGTvtgefB'
    '6r4xfeJbUSw3hNh5fVAv1v2wXbdmyAFMA/pJywhC2iRXzuxpfq68czeM+/cfpJn7SSoNsD13wvP167iMniskLx3bNud/kz8w9pcI'
    'wK6F4MfAfsMHYyDwK5AfIEtgAKuXzU2Xwi9AoYL5XdafPH2WZ+tUc6gL8PdDLVKQk1Y/kQxAaeCwjLJ4CTA5gYV6uWuHlqku5dbI'
    '4f34ac9+3T/cD1iuqFqdlLZ6nEbprv/o26N9lOjtgntkypSR6RPfolPv4fZXrKJqgy1m0yNpHUFIe/y+ez0ZM/qm6XscM+l9o7Vo'
    'qsc7ic5jt3lu0fR5eVJSIM2bNDSuXj2nqFqwtEqswoYXsAwoD+Dr68vnC6ajlSuVbtskujx6pxzzvtkprhY2FkvJqIo3C7CZ6OfP'
    'pzB+1Gup7gZ8fX35aNZ448dEdaxBmYTEp7r+QwJVxg+nTBeBQDlpFUEQhJRBomuAFVXLDdQAq0nV88/VllZPgeTJnZOKWmn++vso'
    'WE16XwK+kZaJkWGAPcHPrHdH8kztaum6QXLlzO6y3hyNAFysaCFjsaQMqXjNtR2Adnp59tQxZAkMSJX3UqZUMUa9PoBJM+zuv/9T'
    'VG2jxWz6TXo6UbHnacsUjTZjweKvePTosbSUgZdfaug8lwGQMWNGl20rCIIgpHEB2CZIeQPUqFaRoKAs0uoplCbPP6cLwADNRQCO'
    'UdjQgOl6uXe3tnRo3Szdt0v2bEH4+HgTHh7hlgCsFikoAnDCjMfcGIJFde/YKtVHHx/YuxPbftzL/kN/6e+qLxVVq2wxm+5Ljycf'
    'Hy5cyq3bd6UhDJQuqboUgAVBEISUSVKYQNsjqqU2X7T0xvP1HLTzz0mLRCtseAOLgUxgDSI2cfRQaRjA29ubnNmjaoHPnrsYRSiG'
    'KBpgcTiMOwuBnAAF8udhXCo0fXY1lubNHEdggL9eVQqYIV0tCIIgCEJ8SAoN8DP6j5rVKkmLp2DKli5BYIA/d8PuARRQVK2wxWw6'
    'Iy0ThQHYzPp9fX1ZMHsivr6+0io2cufKjuWqY8aPx0+ecO7CJYoUcgySpRYVDXB8UVStMzZTfC8vL+ZMe8coNKZqCubPy7tjX2f4'
    'qCl61RBF1b63mE07pOdTBLOA9Bq5vZ3MWYIgCCIAu/owy4VNq5Mxoy8Vy5eWFk/B+Ph4U62yxq69B/SqZzDkwRXsUZ/H6+XX+nej'
    'ZPGi0jAGYvIDdhaAlVw5CfD3I+zefYDsiqrlsJhN16UV3R6PCjBPL/fo3DrN+aF3bNOcLTt+ZsuOPQBewOeKqmkWsylURkCyMyW9'
    '9oOiauVFABYEQUidJLYJdFX9RyWtTJoPEZ4WqFZFc9l/gp3XAAWsEY+HDuwuLRJFAM7hsv7S5Ssu68UPOF58AmQHKFQgH+NGDk6T'
    'N/n+lNHG9HkFgPnS9YIgCIIgpEQB2B72v2yp4tLaqQCnfpK0DQYUVcsI2J19RwztS+bMmaRhnMiRPdhYtOduvWS56loAlkjQcR2P'
    '3YCWYDN9nv4O/n5+aXZMvT9ltLGqs6Jq7WUUCIIgCILgKYntA2wXoEqVEDPR1IBTP4kA7EhbIA9Y00a1b91UWsQFWbMEGot3gWCA'
    'y9EJwIUdNMDFpAXdEn7zAh/q5d7d2lKnZpU0fc8vPv8sndo255s1G/SqhYqq7bWYTRdlRCQb6xVVe5JO772CdL8gCIIIwK6wO/2K'
    'n2TqoEihAmTM6KvnecyvqFpWi9l0W1oGALu9c88ubfDNkEFaJHYB+I4uAEenAc6fTzEWC0gLusWnQDbrM5uf/40YlC5uevL/Xmfv'
    'r79z7sIlsJp+LwGayHBwD0XVgrEt4kWDp7lq60mruk1hRdWiyx91x2I2XZAmEgRBSBoS2wTabttYuGB+ae1UgI+PNwXz5xWBJOqH'
    'YzagEVjNTdu1ekkaJRoCAwOMRfsH3+XLrgXgvEouB3lYWjDWsdgTa55uvL29+XDG//Dzy5w+xlaAPx/NGoe3t/3V9aKiaoNkVMQ6'
    'ZnIoqrYBuAEcjeFfsLRWorEmhnY/r6jacUXVqkszCYIgJD6JpsJSVM0LW7AggNy5ckhrpxJy58rByVNn7fIJ8K+0Co2xaUeqVCzn'
    'rLUUDGTN4iAA39F/RKcBzpNHBGAP5tX8wAd6uW/3dukuvVzNapUY2LsTCxZ/pVfNVFRth8VsCpEREi3zgGYJcaClC9/jyZNwaVED'
    'ZUsnSIyTksA6RdVKWMym+9KqgiAIqVAABnLpxw8OyioRoFPTR3bunMZiXmkRAJ7TfzR4rpa0RgxkcdQAP8AaCCvDjZuhPHz4iEyZ'
    'Mjps76QBFouDmFmETUunFinImDdfTZeNMOr1Afz0836OHj8J4A98oahaXYvZJJKZ83xuXYx+GazWK8Ucg85Fi7e3a2vo2jUqS6O6'
    'ScF8eQgLuxfrdpcuX9FTweUHqgE/S+sJgiCkXgHY+iOavKBCyiRXjuwu+zGdY0+uWt0xVZTghJMPcBbgElAQ4PKVq1HcIbJnCzb6'
    'nQcpqhZgMZvCpCWjCDK9gZeswok3c6b/L91GIc+Y0Zf5sybwYuvePH78GKAmMAaYLCMlCpmAQL3d9m5dIS2SRCz+aKpb2/UaNJLN'
    '2/foRTGXEwRBSGQS0wfYno/D399PWjoV4e+f2WU/pnPK6D/Kl5FMPTHh5AOcFbBH6bVcue5yn7xKbmNRzKCjCr8FgNl6eUCvjtSo'
    'mr6D0JYtXZyRw/sZq8Yqqia5ywVBEARBiJHE1ADbpajMTiaPQsrGyUQ13QvAtgBYWQAC/P2c89wKTgQ4LngFAMf1wq3bd1zuk0fJ'
    'xZlzF4wCsPhzOrIYCAIoVrQQo14fIC0CDOrbhe0//cKB3w4D+ALLFVWrYjGbHkjrCELaJTw8goePHqbfj3efDOJaKAgpXQDOlFEE'
    '4NRE5kyZXPZjOsZuBu7kHy24wOmlnBFr5FkAboa6zqiVN4/4AUeHomr9gBfBavo8972xUfyo0yve3t7MmzmOhs27cdfqa1kGmA4M'
    'l9YRhLTL9p/20vPVken2/nt0eoUZk96WgZBCmDl3MRl8fNL0Pf7+1z8iALuJl/4jIjJSno5UhJeXl8t+TMfYVZp+mWU9IDZ8faMX'
    'gENvRSMASyqk6ITfQsAsvfxqn85UrVReGsZAoQL5mPTOcN4YY/e3HKqo2g8Ws2mntE7s3Lp9lxlzPpGGSCJefP5Z6tWtIQ0hCGmI'
    'eZ98IY0gArCdR/oPd6IgCikHWzAinYfSIk8XAbxkOSBWnDTAmRwE4Gg0wE6B8iTwGvbovZ9h9aOmRLEivD2snzSMCzq3e5ktO/aw'
    '7ce9+vP6uaJqmsVsuiWtEzP37t9nyfI10hBJRL48uUUATnjCsWYcSA/f7JmkuwUhZQvAdsHJFt5fSCU8fPhIBOBoxvJDx8UBwQW+'
    'GRymFV/gpl64GY0GODgoq7GYTVoRgAFAIwAfHzF9jo3ZU8dQr2lnrt8IBWvU8Y+AbtIygpDm2Q70Sgf32R2YId0tCClbALavvN8V'
    'DXCqwklIuSkt8nRl+cEDWQ9wSwj29dXT04DVJxOA0FDXCrmgoCzGYrrPm6aoWhFgpl4e3K8rlSuUlYEVAzlzZGPWu6PpNcjuF9hV'
    'UbXvLWbTamkdQUjTNMGabk8QEl9w8vGRxWgRgGPEbvYYdk8E4NTEjZuhxuI1aRGDBjNULCrdIaNvBqMAbPehjs4HOJtogI3Crxew'
    'BFvu1lIlVEa81lcGlRu89MJzdGjdjJVrN+pVCxVV22sxm+TjWBAEQYg3I1/vz8jX+0tDiAAcLdeBCMD79u27PHz4SFZMUgmXLVeN'
    'RUt6bw+L2RSqqNojIOPdsHs8ePCQzJnFDScmrIGworo+RGcC7aQBTu8m0IOABmBdaZ733lhJd+EB7459nV8O/M75C5cBcmD1o24q'
    'LeOanNmDWffVAmmIJKJwwXzSCAlAxowZyZ0rR7q9/8DAABkEgpASBWCL2fREUbVLQP7IyEjOnLtAyeJFpcVTAWfPXTQWT0mLAFbz'
    'qsIAFy9fQS1SUFokBsaPeo0HD6LGJMmaNYvL7YOzOmiA060JtKJqKgYfr9cGdKdC+dIyoDwgS2AA894bR5tuQ4iIiAB4SVG1gRaz'
    '6WNpnaj4+vpSu0ZlaQghVdHwuVr8vW+DNIQgCClLANZlKWwpTcynz4kAnAp48OAhl6/YrZ6fAOekVQA4qQvAp8+cFwE4Fjq1be7R'
    '9sHBYgJtMH0OAChTqhhvDOklgykO1K5RmQG9OrLws6/1qlmKqu2wmE3/SesIgiAIQvrGO5GPf0L/YT4tclRq4PgJM5FP8zaftJhN'
    'T6RVALB/OP936qy0RgIT4O9njB7tr6haevSXeA2oB1bT57nvjXPOqSx4wOg3BlK6pGofYsByRdV8pGUEQRAEQQTgxOQf/cepM+el'
    'tVMBR46eMBYPS4vYMdnb6N/j0hqJQNasgcZiujKDVlQtGJiml4cP6olWtqQMiniQMaMvH82aYFxEqAX0lpYRBEEQhPRNYptA2wWo'
    'lWs3snXnz9LiKZwwx5RVf0iL2Pld//GX6Zi0RiIQHJRVz+EKVjPoy+no9lsA/gDlSpdg2KCeMiASgPJlSvD2sL5MmbVQr+oCLEpn'
    'zfAICAMCHj16TP1mXWRgpDBsAdt0rkuLCIIgpG4B+CfgApD/0aPHXLkq83oq4iGwSprBzl+2NskU8t8p8pSoLS2SuKS39Fv2nFH/'
    'HDtBwTLPyghIvHktXWExmyIUVdsItI+MjORYiFlGQcrlEobF1nRKKNYUAn43bobKuzbuXJAmiNPzB8ArXQZJa6Tx8ZioJtAWs+kR'
    '1vQToklMXZwBWlvMJokA/XQs3we+kJZIEjZbzKar6eyedyIpx5KCr9PpfQ8Gtkn3p2jMtvfuvXT+rn2Sjp/ThOIhsFqawWPkGy9x'
    '2GExmy6ltIvySqoTKaqWBVt0UyFF88hiNt2QZnA5hjMD7wMdsOYXFRKWm8APwHCL2XQzHY4vDZgFPAdkluGQoPwDLLCYTek64a2i'
    'ajmBPDIcUhx3LGbTGWkG+zj1B94D2gO5pEXc5gnWeCVvWcymndIccRp73YF3gBJJKSOlUUKBTcAwi9l0TZpDEARBEARBEARBEARB'
    'EARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARB'
    'EARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARBEARB'
    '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'
    '/wGpsf2lWolSKgAAAABJRU5ErkJggg=='
)

@lru_cache(maxsize=1)
def piece_sheet():
    with Image.open(io.BytesIO(base64.b64decode(_PIECE_SPRITES))) as sheet:
        return sheet.convert("RGBA")

@lru_cache(maxsize=96)
def piece_image(piece_type, color, size):
    if piece_type not in range(1, 7):
        raise ValueError("Unknown chess piece type")
    col = piece_type - 1  # pawn, knight, bishop, rook, queen, king
    row = 0 if color else 1
    sheet = piece_sheet()
    sprite = sheet.crop((col*160, row*160, (col+1)*160, (row+1)*160))
    return sprite.resize((size,size), Image.Resampling.LANCZOS)


def draw_piece(image, piece, x, y, size):
    sprite = piece_image(piece.piece_type, piece.color, size)
    image.paste(sprite, (x,y), sprite)


def validated_board(fen):
    board = chess.Board(fen)
    if len(board.pieces(chess.KING, chess.WHITE)) != 1 or len(board.pieces(chess.KING, chess.BLACK)) != 1:
        raise ValueError("Puzzle rejected: exactly one king per side is required")
    if not board.is_valid():
        raise ValueError("Puzzle rejected: invalid chess position")
    return board


def graphic(post: dict[str, Any]) -> io.BytesIO:
    width, height = 1080, 1350
    img = Image.new("RGB", (width, height), "#12151C")
    draw = ImageDraw.Draw(img)

    draw.rectangle([0, 0, width, 12], fill="#D4AF37")
    header_font = _load_font(28, bold=True)
    sub_font = _load_font(22, bold=False)
    title_font = _load_font(48, bold=True)
    meta_font = _load_font(26, bold=False)

    draw.text((64, 42), "CHESS CLUB WORLD  |  CCW CHESSWIRE", fill="#D4AF37", font=header_font)
    draw.line([(64, 88), (width - 64, 88)], fill="#2A303C", width=2)

    kind = post.get("kind", "news")
    payload = json.loads(post.get("payload") or "{}")

    if kind == "puzzle" and payload.get("fen"):
        turn_label = "White to Move" if payload.get("turn") == "white" else "Black to Move"
        draw.text(
            (64, 112),
            f"DAILY TACTICAL PUZZLE  •  {turn_label.upper()}  •  RATING ~{payload.get('rating', 1600)}",
            fill="#E5E9F0",
            font=sub_font,
        )

        board_size = 768
        board_x = (width - board_size) // 2
        board_y = 175
        sq_size = board_size // 8
        flip = payload.get("turn") == "black"
        board = validated_board(payload["fen"])
        if payload.get("turn") != ("white" if board.turn else "black"):
            raise ValueError("Puzzle rejected: side to move does not match FEN")

        draw.rectangle(
            [board_x - 8, board_y - 8, board_x + board_size + 8, board_y + board_size + 8],
            outline="#D4AF37",
            width=3,
        )

        last = payload.get("last_move", "")
        highlights = {last[:2],last[2:4]} if len(last)>=4 else set()
        for r_idx in range(8):
            for c_idx in range(8):
                rank = r_idx if flip else 7-r_idx
                file_idx = 7-c_idx if flip else c_idx
                sq = chess.square(file_idx,rank)
                x0,y0 = board_x+c_idx*sq_size,board_y+r_idx*sq_size
                bg = "#EBECD0" if (r_idx+c_idx)%2==0 else "#779556"
                if chess.square_name(sq) in highlights: bg="#C8B653"
                draw.rectangle([x0,y0,x0+sq_size-1,y0+sq_size-1],fill=bg)
                piece = board.piece_at(sq)
                if piece: draw_piece(img,piece,x0+2,y0+2,sq_size-4)
                if c_idx==0: draw.text((x0+3,y0+2),str(rank+1),font=_load_font(16,True),fill="#26352B")
                if r_idx==7: draw.text((x0+sq_size-15,y0+sq_size-20),chr(97+file_idx),font=_load_font(16,True),fill="#26352B")

        y_cursor = board_y + board_size + 42
        for line in _wrap_lines(draw, post.get("title", "Daily Puzzle"), title_font, width - 128)[:2]:
            draw.text((64, y_cursor), line, fill="#FFFFFF", font=title_font)
            y_cursor += 58
        draw.text((64, y_cursor + 8), f"{turn_label} | Find the strongest continuation.", fill="#A3B1C6", font=meta_font)
    else:
        title_lower = post.get("title", "").lower()
        badge = ("RESULT REPORT" if re.search(r"\b(wins|won|defeats|draws|champion|victory)\b",title_lower) else "EVENT REPORT" if re.search(r"\b(announces|begins|schedule|preview)\b",title_lower) else "CHESS DISPATCH")
        draw.rectangle([64, 114, 330, 158], fill="#B91C1C" if int(post.get("score", 0)) >= 90 else "#1E3A5F")
        draw.text((80, 122), badge, fill="#FFFFFF", font=sub_font)

        y_cursor = 210
        for line in _wrap_lines(draw, post.get("title", ""), title_font, width - 128)[:6]:
            draw.text((64, y_cursor), line, fill="#FFFFFF", font=title_font)
            y_cursor += 62

        if payload.get("summary"):
            y_cursor += 24
            for sline in _wrap_lines(draw, payload["summary"], meta_font, width - 128)[:6]:
                draw.text((64, y_cursor), sline, fill="#CBD5E1", font=meta_font)
                y_cursor += 38

        if payload.get("sources"):
            draw.text((64, height - 150), f"Sources: {', '.join(payload['sources'])}", fill="#D4AF37", font=meta_font)

    draw.line([(64, height - 96), (width - 64, height - 96)], fill="#2A303C", width=2)
    draw.text((64, height - 74), stamp(), fill="#94A3B8", font=sub_font)
    draw.text((width - 260, height - 74), "@ccwchess", fill="#D4AF37", font=sub_font)

    buf = io.BytesIO()
    img.save(buf, format="PNG", optimize=True)
    buf.seek(0)
    return buf


def caption(post: dict[str, Any]) -> str:
    kind = post.get("kind", "news")
    payload = json.loads(post.get("payload") or "{}")
    if kind == "puzzle":
        turn = "White to move" if payload.get("turn") == "white" else "Black to move"
        text = (
            f"🧩 {post.get('title', 'CCW Daily Puzzle')}\n"
            f"{turn}. Rating: ~{payload.get('rating', 1600)}.\n"
            "Can you spot the strongest continuation?\n\n"
            "Source: Lichess daily puzzle\nChess Club World | CCW ChessWire"
        )
    else:
        src_lines = "\n".join(
            f"• {e.get('source', 'Source')}: {e.get('url', '')}"
            for e in (payload.get("evidence") or [])[:3]
            if e.get("url")
        )
        summary = f"\n{payload['summary']}" if payload.get("summary") else ""
        text = f"♟️ {post.get('title', '')}{summary}\n\n{src_lines}\n\nChess Club World | CCW ChessWire"
    return str(payload.get("edited_caption") or text)[:950]


# ==============================================================================
# 7. PUBLISHING, ELIGIBILITY & SCHEDULER
# ==============================================================================

def eligible(post: dict[str, Any]) -> bool:
    if setting("paused", "0") == "1" or setting("armed", "0") != "1":
        return False
    if post.get("state") != "pending" or int(post.get("sensitive", 0)) == 1:
        return False

    mode = setting("mode", "manual")
    if mode == "manual":
        return False

    day_cnt = counts()
    if day_cnt["total"] >= int(setting("hard_limit", str(HARD_DAILY_LIMIT))):
        return False

    breaking = int(post.get("score", 0)) >= 90
    if day_cnt["total"] >= int(setting("daily_limit", str(DEFAULT_DAILY_LIMIT))) and not breaking:
        return False

    last_sent = setting("last_sent_at", "")
    if last_sent and not breaking:
        try:
            if (now() - datetime.fromisoformat(last_sent)) < timedelta(minutes=MIN_INTERVAL_MINUTES):
                return False
        except ValueError:
            pass

    local_hour = now().astimezone(IST).hour
    if post.get("kind") == "puzzle":
        return mode in ("hybrid", "auto") and PUZZLE_HOUR <= local_hour < 23 and not day_cnt["news"] and not day_cnt["puzzle"] and (now()-datetime.fromisoformat(post["created_at"])) < timedelta(hours=48)
    if not 8 <= local_hour < 23: return False
    dates = [publication_date(e.get("published", "")) for e in json.loads(post["payload"]).get("evidence", [])]
    if not any(d and d >= now()-timedelta(hours=NEWS_MAX_AGE_HOURS) for d in dates): return False

    if mode == "auto":
        payload = json.loads(post.get("payload") or "{}")
        return (
            int(post.get("score", 0)) >= int(setting("threshold", str(DEFAULT_THRESHOLD)))
            and len(payload.get("sources") or []) >= 2
        )

    return False


async def preview(app: Any, chat_id: int, post: dict[str, Any] | None) -> None:
    if post is None:
        await app.bot.send_message(chat_id=chat_id, text="Post not found.")
        return
    markup = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton("Approve & Publish", callback_data=f"a:{post['id']}"),
                InlineKeyboardButton("Reject", callback_data=f"r:{post['id']}"),
            ]
        ]
    )
    await app.bot.send_photo(
        chat_id=chat_id,
        photo=graphic(post),
        caption=f"[{post['id']}] score={post['score']} state={post['state']}\n\n{caption(post)}"[:1020],
        reply_markup=markup if post["state"] == "pending" else None,
    )


async def publish(app: Any, post_id: str, manual: bool = False) -> str:
    post = getpost(post_id)
    if not post:
        return "Post not found."
    if post["state"] != "pending":
        return "Post is " + post["state"] + ". Use /restore ID only for rejected posts."
    if counts()["total"] >= int(setting("hard_limit",str(HARD_DAILY_LIMIT))): return "Daily hard limit reached."
    try:
        image = graphic(post)
    except Exception as exc:
        return "Rendering failed: " + safe_error(exc)
    if not manual and not eligible(post):
        return "Not eligible for automatic publishing."
    if setting("paused", "0") == "1":
        return "Bot is paused. Run /resume first."
    if setting("armed", "0") != "1":
        return "Bot is disarmed. Run /arm CONFIRM first."

    if active_chat() is None:
        return "No destination selected. Use /addchat or /usechat."

    with db() as c:
        changed = c.execute(
            "UPDATE posts SET state = 'sending', error = NULL WHERE id = ? AND state = 'pending'",
            (post_id,),
        ).rowcount
    if changed == 0:
        return "Post state changed; skipped."

    try:
        markup = None
        if post["kind"] == "puzzle":
            me = await app.bot.get_me()
            payload = json.loads(post["payload"])
            markup = InlineKeyboardMarkup([[InlineKeyboardButton("Hint",url=f"https://t.me/{me.username}?start=h_{post_id}"),InlineKeyboardButton("Solution",url=f"https://t.me/{me.username}?start=s_{post_id}")],[InlineKeyboardButton("Solve on Lichess",url=payload["url"])]])
        msg = await app.bot.send_photo(chat_id=active_chat(), photo=image, caption=caption(post),reply_markup=markup)
        ts_now = now()
        with db() as c:
            c.execute(
                """
                UPDATE posts
                SET state = 'sent', sent_at = ?, sent_day = ?, tg_message_id = ?, error = NULL
                WHERE id = ?
                """,
                (ts_now.isoformat(), day_key(ts_now), str(msg.message_id), post_id),
            )
        put("last_sent_at", ts_now.isoformat())
        audit("publish", f"{post_id}:chat={msg.chat_id}:msg={msg.message_id}")
        return f"Published {post_id} (message_id={msg.message_id})."
    except Exception as exc:
        err_name = type(exc).__name__
        ambiguous = err_name not in {"BadRequest", "Forbidden", "RetryAfter", "InvalidToken"}
        next_state = "uncertain" if ambiguous else "pending"
        with db() as c:
            c.execute(
                "UPDATE posts SET state = ?, error = ? WHERE id = ?",
                (next_state, safe_error(exc), post_id),
            )
        return f"Publish issue ({next_state}): {safe_error(exc)}"


async def tick(context: Any) -> None:
    try:
        if setting("paused", "0") == "1":
            return
        async with LOCK:
            await scan()
            for item in pending():
                if item["kind"] == "news" and eligible(item):
                    await publish(context.application, item["id"])

            for item in pending():
                if item["kind"] != "news" or item["score"] < int(setting("threshold",str(DEFAULT_THRESHOLD))): continue
                if now()-datetime.fromisoformat(item["created_at"]) > timedelta(hours=NEWS_MAX_AGE_HOURS): continue
                for owner_id in OWNERS:
                    key = f"notified:{owner_id}:{item['id']}"
                    if not setting(key):
                        try:
                            await preview(context.application,owner_id,item)
                            put(key,"1")
                        except Exception as exc: LOG.warning("Owner preview: %s",safe_error(exc))
            local = now().astimezone(IST)
            if PUZZLE_HOUR <= local.hour < 23 and not counts().get("news") and not counts().get("puzzle"):
                try:
                    post = await get_puzzle()
                    if post["state"] == "pending" and now()-datetime.fromisoformat(post["created_at"]) < timedelta(hours=48):
                        if setting("mode") in ("hybrid", "auto") and setting("armed") == "1":
                            await publish(context.application, post["id"])
                        else:
                            for owner_id in OWNERS:
                                key = f"notified:{owner_id}:{post['id']}"
                                with db() as c:
                                    seen = c.execute("SELECT 1 FROM settings WHERE k = ?", (key,)).fetchone()
                                if not seen:
                                    await preview(context.application, owner_id, post)
                                    put(key, "1")
                except Exception as exc:
                    LOG.warning("Puzzle job failed: %s", safe_error(exc))
    except Exception as exc:
        LOG.error("Scheduler failure: %s", safe_error(exc))


# ==============================================================================
# 8. TELEGRAM HANDLERS & OWNER CONTROL PANEL
# ==============================================================================

def owner(update: Any) -> bool:
    return bool(
        update.effective_user
        and update.effective_user.id in OWNERS
        and update.effective_chat
        and update.effective_chat.type == "private"
    )


async def start(update: Any, context: Any) -> None:
    if (
        update.effective_chat.type == "private"
        and context.args
        and re.fullmatch(r"[hs]_p[0-9a-f]{24}", context.args[0])
    ):
        arg = context.args[0]
        post = getpost(arg[2:])
        if not post or post["kind"] != "puzzle" or post["state"] != "sent":
            await update.message.reply_text("Puzzle unavailable.")
            return
        p = json.loads(post["payload"])
        b = chess.Board(p["fen"])
        if arg[0] == "h":
            move = chess.Move.from_uci(p["solution"][0])
            piece = b.piece_at(move.from_square)
            piece_name = chess.piece_name(piece.piece_type) if piece else "piece"
            text = f"Hint: start with the {piece_name} on {chess.square_name(move.from_square)}."
        else:
            text = f"Solution: {' '.join(p['san'])}\n\nExplore variations: {p['url']}"
        await update.message.reply_text(text)
        return

    await update.message.reply_text(
        "CCW ChessWire\n"
        + (HELP_TEXT if owner(update) else "Open a puzzle hint or solution from the CCW channel.")
    )


async def command(update: Any, context: Any) -> None:
    if not owner(update):
        return
    cmd = update.message.text.split()[0].split("@")[0][1:].lower()
    args = context.args or []
    reply = update.message.reply_text

    try:
        if cmd == "help":
            await reply(HELP_TEXT)
            return
        if cmd == "pause":
            put("paused", "1")
            audit("pause", update.effective_user.id)
            await reply("Paused. A send already in flight may still complete.")
            return
        if cmd == "disarm":
            put("armed", "0")
            await reply("Production sending disabled.")
            return

        async with LOCK:
            if cmd == "status":
                await reply(
                    f"Destination: {active_chat()}\n"
                    f"Mode: {setting('mode')}\n"
                    f"Armed: {setting('armed')}\n"
                    f"Paused: {setting('paused')}\n"
                    f"Today: {counts()}\n"
                    f"Pending: {len(pending())}\n"
                    f"Last scan: {setting('last_scan')}"
                )
            elif cmd in ("diagnose", "testchannel"):
                try:
                    chat = await validate_chat(context.bot, active_chat())
                    await reply(f"Destination: {chat.title} ({chat.id})\nType: {chat.type}\nBot is admin; channel post permission checked. No message sent.")
                except Exception as exc:
                    await reply("Channel validation failed: " + safe_error(exc) + "\nUse @channelusername or the full negative Bot API chat ID, and grant Post Messages permission.")
                if cmd == "diagnose":
                    await reply(f"Database: OK\nMode: {setting('mode')}\nArmed: {setting('armed')}\nPending: {len(pending())}\nLast scan: {setting('last_scan')}\nUse /sources for HTTP and parsing details.")
            elif cmd == "edit" and len(args)>=2:
                post = getpost(args[0])
                if not post or post["state"] != "pending":
                    await reply("Only pending posts can be edited."); return
                payload=json.loads(post["payload"])
                payload["edited_caption"]=" ".join(args[1:])[:950]
                with db() as c: c.execute("UPDATE posts SET payload=? WHERE id=?",(json.dumps(payload),post["id"]))
                await preview(context.application,update.effective_chat.id,getpost(post["id"]))
            elif cmd == "chats":
                with db() as c:
                    rows = c.execute("SELECT * FROM destinations ORDER BY title").fetchall()
                await reply("Active: " + str(active_chat()) + "\n" + ("\n".join(f"{r['chat_id']} | {r['title']} ({r['kind']})" for r in rows) or "No saved destinations.") + "\n/addchat @username or negative ID; /usechat ID; /removechat ID. Private groups: /register inside the group.")
            elif cmd == "addchat" and len(args) == 1:
                chat = await validate_chat(context.bot, chat_arg(args[0]))
                save_chat(chat, select=True)
                await reply(f"Saved and selected: {chat.title} ({chat.id}). Disarmed. /arm CONFIRM, then /puzzlenow CONFIRM to send now.")
            elif cmd == "usechat" and len(args) == 1:
                target = chat_arg(args[0])
                with db() as c:
                    row = c.execute("SELECT 1 FROM destinations WHERE chat_id=?", (target,)).fetchone()
                if not row:
                    await reply("Not saved. Use /addchat first."); return
                chat = await validate_chat(context.bot, target)
                save_chat(chat, select=True)
                await reply(f"Selected {chat.title}. Disarmed. Use /arm CONFIRM.")
            elif cmd == "removechat" and len(args) == 1:
                target = chat_arg(args[0])
                if not isinstance(target,int):
                    await reply("Use the numeric ID from /chats."); return
                selected = active_chat() == target
                with db() as c:
                    c.execute("DELETE FROM destinations WHERE chat_id=?", (target,))
                    if selected:
                        for k,v in (("active_chat",""),("destination_configured","1"),("armed","0")):
                            c.execute("INSERT INTO settings(k,v) VALUES(?,?) ON CONFLICT(k) DO UPDATE SET v=excluded.v",(k,v))
                await reply("Removed. Active destination cleared and disarmed." if selected else "Removed from saved destinations.")
            elif cmd == "arm":
                chat = await validate_chat(context.bot, active_chat())
                if args not in (["CONFIRM"], ["CONFIRM", "PUZZLE"]):
                    await reply(f"Arm posting to {chat.title} ({chat.id})? /arm CONFIRM enables posting; /arm CONFIRM PUZZLE also sends today's puzzle immediately.")
                    return
                save_chat(chat, select=True)
                put("armed", "1")
                audit("arm", chat.id)
                await reply(f"Armed for {chat.title}. Mode: {setting('mode')}. /puzzlenow CONFIRM sends immediately.")
                if args == ["CONFIRM", "PUZZLE"]:
                    post = await get_puzzle(fresh_only=True)
                    await reply(await publish(context.application, post["id"], manual=True))
            elif cmd == "puzzlenow":
                if args != ["CONFIRM"]:
                    await reply(f"Send today's puzzle to {active_chat()} now? /puzzlenow CONFIRM"); return
                if setting("armed") != "1" or setting("paused") == "1":
                    await reply("Arm and resume first."); return
                await validate_chat(context.bot, active_chat())
                post = await get_puzzle(fresh_only=True)
                await reply(await publish(context.application, post["id"], manual=True))
            elif cmd == "restore" and len(args) == 1:
                with db() as c:
                    changed = c.execute("UPDATE posts SET state='pending',error=NULL WHERE id=? AND state='rejected'", (args[0],)).rowcount
                await reply("Restored to pending." if changed else "Only rejected posts can be restored.")
            elif cmd == "resume":
                put("paused", "0")
                await reply("Resumed.")
            elif cmd == "mode" and not args:
                await reply(f"Current mode: {setting('mode')}. /mode manual, /mode hybrid, /mode auto CONFIRM")
            elif cmd == "mode" and args == ["auto"]:
                await reply(
                    "Auto mode publishes matching reports from two sources, not independently verified facts. "
                    "To accept this limitation: /mode auto CONFIRM"
                )
            elif cmd == "mode" and args in (["manual"], ["hybrid"], ["auto", "CONFIRM"]):
                put("mode", args[0])
                await reply("Mode: " + args[0])
            elif cmd in ("threshold", "limit") and len(args) == 1:
                n = int(args[0])
                valid = (60 <= n <= 100) if cmd == "threshold" else (1 <= n <= int(setting("hard_limit", str(HARD_DAILY_LIMIT))))
                if not valid:
                    await reply("Invalid range.")
                    return
                put("threshold" if cmd == "threshold" else "daily_limit", n)
                await reply("Updated.")
            elif cmd == "scan":
                await reply(f"New candidates: {await scan()}")
            elif cmd == "puzzle":
                post = await get_puzzle(fresh_only=True)
                if post["state"] == "rejected":
                    await reply(f"Today's puzzle was previously rejected. /restore {post['id']} to approve it again.")
                elif post["state"] == "sent":
                    await reply("Today's puzzle has already been published. No duplicate will be sent.")
                await preview(context.application, update.effective_chat.id, post)
            elif cmd == "preview" and len(args) == 1:
                await preview(context.application, update.effective_chat.id, getpost(args[0]))
            elif cmd == "queue":
                await reply(
                    "\n".join(f"{p['id']} | {p['score']} | {p['title'][:85]}" for p in pending()[:15])
                    or "Queue empty."
                )
            elif cmd == "sources":
                with db() as c:
                    rows = {r["source"]: dict(r) for r in c.execute("SELECT * FROM source_health")}
                lines = []
                for name, url in [*FEEDS, ("Lichess daily", LICHESS_DAILY_URL)]:
                    row = rows.get(name)
                    lines.append(f"{name} — {row['status']} ({row['ts']})\n{row['detail']}\n{url}" if row else f"{name} — not checked yet\n{url}")
                await reply("\n\n".join(lines) + "\n\nUse /scan to refresh news; /puzzle to refresh the daily puzzle.", disable_web_page_preview=True)
            elif cmd == "history":
                with db() as c:
                    rows = c.execute(
                        "SELECT id, state, title FROM posts WHERE state IN ('sent', 'uncertain') ORDER BY sent_at DESC LIMIT 15"
                    ).fetchall()
                await reply("\n".join(f"{r['id']} {r['state']} {r['title'][:65]}" for r in rows) or "No history.")
            elif cmd == "reconcile" and len(args) == 2 and args[1] in ("sent", "retry"):
                state = "sent" if args[1] == "sent" else "pending"
                with db() as c:
                    changed = c.execute(
                        """
                        UPDATE posts
                        SET state = ?,
                            error = NULL,
                            sent_day = CASE WHEN ? = 'pending' THEN NULL ELSE sent_day END,
                            sent_at = CASE WHEN ? = 'pending' THEN NULL ELSE sent_at END
                        WHERE id = ? AND state = 'uncertain'
                        """,
                        (state, state, state, args[0]),
                    ).rowcount
                audit("reconcile", str(args))
                await reply("Updated. Verify channel history before retrying." if changed else "Not uncertain.")
            else:
                await reply(HELP_TEXT)
    except Exception as exc:
        LOG.warning("Command failed: %s", safe_error(exc))
        await reply("Command failed: " + safe_error(exc))


async def callback(update: Any, context: Any) -> None:
    q = update.callback_query
    if not owner(update):
        await q.answer("Not authorized", show_alert=True)
        return
    await q.answer()
    action, pid = q.data.split(":", 1)
    async with LOCK:
        if action == "r":
            with db() as c:
                changed = c.execute("UPDATE posts SET state = 'rejected' WHERE id = ? AND state = 'pending'", (pid,)).rowcount
            result = "Rejected." if changed else "Post is no longer pending."
        else:
            result = await publish(context.application, pid, manual=True)
    await q.message.reply_text(result)


async def error_handler(update: Any, context: Any) -> None:
    LOG.error("Handler error: %s", safe_error(context.error))


# ==============================================================================
# 9. SELF-TESTS, PREVIEW GENERATOR & ENTRYPOINT
# ==============================================================================

def self_test() -> None:
    import tempfile

    global DB_PATH
    old_db = DB_PATH
    try:
        with tempfile.TemporaryDirectory() as tmp:
            DB_PATH = str(Path(tmp) / "test.sqlite")
            init()
            assert importance("Gukesh wins World Chess Championship final") >= 75
            assert importance("Titled Tuesday giveaway") == 20
            assert similar("Gukesh wins World Chess Championship", "Gukesh wins the World Chess Championship")
            assert not similar("World Championship Game 1 recap", "Candidates round 7 standings")
            assert urlclean("https://example.com/a?utm_source=x&k=1") == "https://example.com/a?k=1"

            fixture = {
                "game": {"pgn": "1. e4 e5 2. Nf3 Nc6 *"},
                "puzzle": {"id": "fixture", "initialPly": 1, "solution": ["g1f3", "b8c6"], "rating": 1700},
            }
            p = puzzle_payload(fixture)
            assert chess.Board(p["fen"]).turn == chess.WHITE
            assert p["san"] == ["Nf3", "Nc6"]
            assert validated_board(p["fen"]).king(chess.WHITE) is not None
            assert validated_board(p["fen"]).king(chess.BLACK) is not None
            try:
                validated_board("8/8/8/8/8/8/8/4K3 w - - 0 1")
            except ValueError:
                pass
            else:
                raise AssertionError("Missing black king must be rejected")
            sprites = [piece_image(k, color, 96).tobytes() for color in (True, False) for k in range(1,7)]
            assert len(set(sprites)) == 12

            assert addpost("fixture", "puzzle", "Test", p, 55) == 1
            assert addpost("fixture", "puzzle", "Test", p, 55) == 0

            post = getpost("fixture")
            assert post is not None
            assert Image.open(graphic(post)).size == (1080, 1350)
            assert len(caption(post)) < 1024

            assert not eligible(post)
            put("mode", "hybrid")
            assert not eligible(post)
            put("armed", "1")
            assert eligible(post) == (PUZZLE_HOUR <= now().astimezone(IST).hour < 23)

            with db() as c:
                c.execute("UPDATE posts SET state = 'sending' WHERE id = 'fixture'")
            init()
            assert getpost("fixture")["state"] == "uncertain"
    finally:
        DB_PATH = old_db
    print("Core self-tests passed.")


def previews() -> None:
    out_dir = ROOT / "previews"
    out_dir.mkdir(parents=True, exist_ok=True)
    p = {
        "fen": chess.Board().fen(),
        "turn": "white",
        "rating": 1700,
        "url": "https://lichess.org/training",
        "solution": ["e2e4"],
        "san": ["e4"],
    }
    for kind, title, payload in [
        ("puzzle", "Example board — layout only", p),
        (
            "news",
            "DEMO: World Chess Championship final result",
            {
                "summary": "Sample news card generated for local layout inspection.",
                "sources": ["Example"],
                "evidence": [{"source": "Example", "url": "https://example.com", "published": stamp()}],
            },
        ),
    ]:
        post = {"kind": kind, "title": title, "score": 92, "payload": json.dumps(payload)}
        path = out_dir / f"ccw_demo_{kind}.png"
        path.write_bytes(graphic(post).getvalue())
        print(path)


def main() -> None:
    parser = argparse.ArgumentParser(description="CCW ChessWire Autonomous Chess Media Bot")
    parser.add_argument("--self-test", action="store_true", help="Run offline self-tests")
    parser.add_argument("--preview", action="store_true", help="Generate sample PNG graphics")
    args = parser.parse_args()

    if args.self_test:
        self_test()
        return
    if args.preview:
        previews()
        return

    if Application is None:
        raise SystemExit("Install python-telegram-bot[job-queue]")

    token = os.getenv("TELEGRAM_BOT_TOKEN", "")
    if not token or not OWNERS:
        raise SystemExit("Set TELEGRAM_BOT_TOKEN and OWNER_TELEGRAM_IDS first. Destination can be set in bot DM.")

    if not re.fullmatch(r"[0-9]+:[A-Za-z0-9_-]+", token):
        raise SystemExit("Malformed TELEGRAM_BOT_TOKEN. Check .env for stray quotation marks or spaces.")
    class RedactingFormatter(logging.Formatter):
        def format(self, record):
            return super().format(record).replace(token, "[REDACTED]")
    for handler in logging.getLogger().handlers:
        handler.setFormatter(RedactingFormatter("%(asctime)s | %(levelname)s | %(name)s | %(message)s"))
    init()
    put("armed", "0")  # Explicitly re-arm after restart, including upgrades.
    app = Application.builder().token(token).build()
    app.add_handler(CommandHandler("start", start))
    app.add_handler(CommandHandler("register", register_group))
    app.add_handler(
        CommandHandler(
            [
                "help",
                "chats", "addchat", "usechat", "removechat", "puzzlenow", "restore",
                "status",
                "diagnose",
                "testchannel",
                "edit",
                "scan",
                "queue",
                "puzzle",
                "preview",
                "mode",
                "arm",
                "disarm",
                "pause",
                "resume",
                "threshold",
                "limit",
                "sources",
                "history",
                "reconcile",
            ],
            command,
        )
    )
    app.add_handler(CallbackQueryHandler(callback, pattern=r"^[ar]:[a-z0-9]{1,40}$"))
    app.add_error_handler(error_handler)

    if app.job_queue is None:
        raise SystemExit("Install python-telegram-bot[job-queue]")
    app.job_queue.run_repeating(tick, interval=900, first=5, job_kwargs={"max_instances": 1, "coalesce": True})
    try:
        app.run_polling(allowed_updates=["message", "callback_query"])
    except InvalidToken:
        raise SystemExit("Telegram rejected TELEGRAM_BOT_TOKEN. Obtain a valid token from BotFather.") from None


if __name__ == "__main__":
    main()
