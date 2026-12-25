"""Полный путь: Telegram шлёт запросы собранному боту, вместо Telegram и Claude — заглушки."""

import asyncio
import base64
import hashlib
import json
import os
import signal
import socket
import stat
import sys
from pathlib import Path

import aiohttp
import pytest
from aiohttp import web
from pictures import picture
from PIL import Image

ROOT = Path(__file__).parent.parent
BOT = ROOT / ".lake/build/bin/laundry-bot"

TOKEN = "42:TEST"
SECRET = hashlib.sha256(f"webhook:{TOKEN}".encode()).hexdigest()
CLAUDE = '''#!{python}
import json, os, shutil, sys, time
from pathlib import Path
if sys.argv[1] == "plugin":
    sys.exit()
log = Path(os.environ["HOME"], "runs.jsonl")
shutil.copytree(os.environ["PAGES_DIR"], Path(os.environ["HOME"], "pages"), dirs_exist_ok=True)
pages = sorted(p.name for p in Path(os.environ["PAGES_DIR"]).iterdir())
with log.open("a") as f:
    f.write(json.dumps({{"pages": pages, "prompt": sys.argv[2], "env": sorted(os.environ), "start": time.time()}}) + "\\n")
mode = Path(os.environ["HOME"], "mode")
mode = mode.read_text() if mode.exists() else ""
status = "failed" if mode == "no google" else "connected"
print(json.dumps({{"type": "system", "subtype": "init",
      "mcp_servers": [{{"name": "plugin:mcp-google-sheets:google-sheets", "status": status}}]}}), flush=True)
time.sleep(1)
with log.open("a") as f:
    f.write(json.dumps({{"end": time.time()}}) + "\\n")
report = Path(os.environ["HOME"], "report")
text = report.read_text() if report.exists() else "Лимит исчерпан" if mode == "limit" else "Внесено 12 записей"
print(json.dumps({{"type": "result", "is_error": mode == "limit", "result": text}}))
'''


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Stand:
    def __init__(self, home: Path):
        self.home, self.sent, self.webhook, self.update_id = home, [], None, 0
        self.slow, self.chats = 0, []
        self.files = {"ok": picture((60, 80)), "broken": b"broken", "cut": picture((600, 800))[:100_000]}
        self.port = free_port()

    async def telegram(self, request: web.Request) -> web.Response:
        if request.path.startswith("/file/"):
            return web.Response(body=self.files.get(request.path.rsplit("/", 1)[1], self.files["ok"]))
        if request.path == "/google":
            if (self.home / "bad_login").exists():
                return web.json_response({"error": "invalid_grant"}, status=400)
            return web.json_response({"access_token": "short-lived"})
        data, method = dict(await request.post()), request.path.rsplit("/", 1)[1]
        result: object = True
        if method == "setWebhook":
            self.webhook = data
        elif method == "getFile":
            result = {"file_id": data["file_id"], "file_unique_id": "u", "file_path": data["file_id"]}
        elif method == "sendMessage":
            await asyncio.sleep(self.slow)
            self.sent.append(data["text"])
            self.chats.append(data["chat_id"])
            result = {"message_id": 1, "date": 0, "chat": {"id": 7, "type": "private"}, "text": data["text"]}
        return web.json_response({"ok": True, "result": result})

    async def start(self, **env) -> None:
        app = web.Application()
        app.router.add_route("*", "/{path:.*}", self.telegram)
        self.runner = web.AppRunner(app)
        await self.runner.setup()
        api = free_port()
        await web.TCPSite(self.runner, "127.0.0.1", api).start()
        claude = self.home / "bin/claude"
        claude.parent.mkdir()
        claude.write_text(CLAUDE.format(python=sys.executable))
        claude.chmod(claude.stat().st_mode | stat.S_IEXEC)
        login = base64.b64encode(json.dumps({"refresh_token": "r"}).encode()).decode()
        self.bot = await asyncio.create_subprocess_exec(
            BOT, env={
                **os.environ, "HOME": str(self.home), "PATH": f"{claude.parent}:{os.environ['PATH']}",
                "TELEGRAM_TOKEN": TOKEN, "TELEGRAM_API": f"http://127.0.0.1:{api}", "PORT": str(self.port),
                "PUBLIC_HOST": "bot.test", "GOOGLE_LOGIN": login, "SPREADSHEET_ID": "sheet",
                "CLAUDE_CODE_OAUTH_TOKEN": "claude", "GOOGLE_TOKEN_URL": f"http://127.0.0.1:{api}/google",
                "NO_PROXY": "127.0.0.1", "LAUNDRY_WORKDIR": str(ROOT / "workdir"), **env})
        await self.until(lambda: self.webhook)

    async def message(self, secret=SECRET, **fields) -> int:
        self.update_id += 1
        body = {"update_id": self.update_id, "message": {
            "message_id": self.update_id, "date": 0, "chat": {"id": 7, "type": "private"}, **fields}}
        async with (aiohttp.ClientSession() as http, http.post(
                f"http://127.0.0.1:{self.port}/webhook", json=body,
                headers={"X-Telegram-Bot-Api-Secret-Token": secret}) as response):
            return response.status

    async def photo(self, name="ok", **fields) -> int:
        size = {"file_id": name, "file_unique_id": "u", "width": 60, "height": 80}
        return await self.message(photo=[size], **fields)

    async def until(self, ready, seconds=15) -> None:
        async with asyncio.timeout(seconds):
            while not ready():
                await asyncio.sleep(0.05)

    def runs(self) -> list[dict]:
        log = self.home / "runs.jsonl"
        return [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []


@pytest.fixture
async def stand(tmp_path):
    stand = Stand(tmp_path)
    yield stand
    if stand.bot.returncode is None:
        stand.bot.kill()
        await stand.bot.wait()
    await stand.runner.cleanup()


async def test_album_goes_to_one_session(stand):
    await stand.start()
    assert stand.webhook["url"] == "https://bot.test/webhook"
    assert await stand.photo(media_group_id="a", caption="за 5 декабря") == 200
    assert await stand.photo(media_group_id="a") == 200
    await stand.until(lambda: len(stand.sent) == 2)
    assert stand.sent == ["Принято фото: 2. Напишу, когда внесу в таблицу.", "Внесено 12 записей"]
    run = stand.runs()[0]
    assert run["pages"] == ["page-01.jpg", "page-02.jpg"]
    assert "Страниц: 2" in run["prompt"]
    assert "за 5 декабря" in run["prompt"]
    assert "CLAUDE_CODE_OAUTH_TOKEN" in run["env"]
    assert not {"TELEGRAM_TOKEN", "GOOGLE_LOGIN"} & set(run["env"])
    login = stand.home / ".config/google-mcp/login.json"
    assert stat.S_IMODE(login.stat().st_mode) == 0o600


async def test_sessions_never_overlap(stand):
    await stand.start()
    await stand.photo()
    await stand.until(lambda: stand.runs())
    await stand.photo()
    await stand.until(lambda: stand.sent.count("Внесено 12 записей") == 2)
    first, end, second, _ = stand.runs()
    assert first["start"] < end["end"] <= second["start"]


async def test_foreign_requests_are_refused(stand):
    await stand.start()
    assert await stand.photo() == 200
    assert await stand.message(secret="чужой".encode().hex(), text="привет") == 401


@pytest.mark.parametrize(("mode", "answer"), [
    ("limit", "Не получилось: Лимит исчерпан"), ("no google", "Не получилось: Google Таблицы не подключились")])
async def test_failure_reaches_the_chat(stand, mode, answer):
    (stand.home / "mode").write_text(mode)
    await stand.start()
    await stand.photo()
    await stand.until(lambda: len(stand.sent) == 2)
    assert stand.sent[1].startswith(answer)


@pytest.mark.parametrize("name", ["broken", "cut"])
async def test_broken_photo_stops_the_batch(stand, name):
    await stand.start()
    await stand.photo(name)
    await stand.until(lambda: len(stand.sent) == 2)
    assert "не открылось" in stand.sent[1]
    assert not stand.runs()


async def test_text_gets_a_hint_and_idle_bot_exits_cleanly(stand):
    await stand.start(IDLE_SECONDS="2")
    await stand.message(text="привет")
    await stand.until(lambda: stand.sent)
    assert stand.sent[0].startswith("Пришлите фото")
    assert await asyncio.wait_for(stand.bot.wait(), 15) == 0


async def test_stop_signal_lets_the_session_finish(stand):
    await stand.start()
    await stand.photo()
    await stand.until(lambda: stand.runs())
    stand.bot.send_signal(signal.SIGTERM)
    assert await asyncio.wait_for(stand.bot.wait(), 15) == 0
    assert stand.sent[-1] == "Внесено 12 записей"


async def test_expired_google_login_does_not_start_claude(stand):
    (stand.home / "bad_login").touch()
    await stand.start()
    await stand.photo()
    await stand.until(lambda: len(stand.sent) == 2)
    assert "Google не принял вход" in stand.sent[1]
    assert not stand.runs()


async def test_repeated_update_is_ignored(stand):
    await stand.start()
    await stand.photo()
    stand.update_id -= 1
    await stand.photo()
    await stand.until(lambda: "Внесено 12 записей" in stand.sent)
    assert stand.runs()[0]["pages"] == ["page-01.jpg"]


async def test_pages_keep_the_order_and_stand_upright(stand):
    exif = Image.Exif()
    exif[0x0112] = 6
    stand.files["turned"] = picture((300, 200), exif=exif)
    stand.files["heic"] = picture((320, 200), "HEIF")
    stand.files["png"] = picture((340, 200), "PNG")
    await stand.start()
    for name in ("turned", "heic", "png"):
        await stand.message(document={"file_id": name, "file_unique_id": "u", "mime_type": "image/x"})
    await stand.until(lambda: "Внесено 12 записей" in stand.sent)
    pages = [Image.open(page) for page in sorted((stand.home / "pages").iterdir())]
    assert [page.size for page in pages] == [(200, 300), (320, 200), (340, 200)]
    assert {page.format for page in pages} == {"JPEG"}


async def test_long_report_arrives_whole(stand):
    report = "Строка «отчёта» с \\ и \"кавычками\" 🧺\n\n\n" * 300 + "конец"
    (stand.home / "report").write_text(report)
    await stand.start()
    await stand.photo()
    await stand.until(lambda: stand.sent and stand.sent[-1].endswith("конец"))
    assert "".join(stand.sent[1:]) == report
    assert all(len(part.encode("utf-16-le")) // 2 <= 4096 for part in stand.sent)
    assert len(stand.sent) > 2


async def test_big_file_is_refused(stand):
    await stand.start()
    await stand.message(document={"file_id": "ok", "mime_type": "image/jpeg", "file_size": 21 * 1024 * 1024})
    await stand.until(lambda: stand.sent)
    assert "больше 20 МБ" in stand.sent[0]


async def test_group_chatter_is_ignored(stand):
    await stand.start()
    await stand.message(text="привет", chat={"id": -5, "type": "group"})
    await stand.message(text="привет")
    await stand.until(lambda: stand.sent)
    await asyncio.sleep(1)
    assert len(stand.sent) == 1


async def test_each_chat_gets_its_own_answer(stand):
    await stand.start()
    await stand.photo()
    await stand.photo(chat={"id": 8, "type": "private"})
    await stand.until(lambda: sum(text == "Внесено 12 записей" for text in stand.sent) == 2, 20)
    assert [run["pages"] for run in stand.runs() if "pages" in run] == [["page-01.jpg"]] * 2
    assert sorted(stand.chats) == ["7", "7", "8", "8"]


async def test_empty_report_is_not_silence(stand):
    (stand.home / "report").write_text(" \n ")
    await stand.start()
    await stand.photo()
    await stand.until(lambda: len(stand.sent) == 2)
    assert "отчёт пустой" in stand.sent[1]


async def test_slow_answer_is_sent_before_exit(stand):
    stand.slow = 3
    await stand.start()
    await stand.photo()
    await stand.until(lambda: stand.runs() and "end" in stand.runs()[-1])
    stand.bot.send_signal(signal.SIGTERM)
    assert await asyncio.wait_for(stand.bot.wait(), 20) == 0
    assert stand.sent[-1] == "Внесено 12 записей"
