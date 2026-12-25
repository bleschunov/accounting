"""Полный путь: Telegram шлёт запросы боту, вместо Telegram и Claude — заглушки."""

import asyncio
import base64
import hashlib
import json
import os
import signal
import socket
import stat
import sys
from io import BytesIO
from pathlib import Path

import aiohttp
import pytest
from aiohttp import web
from PIL import Image

TOKEN = "42:TEST"
SECRET = hashlib.sha256(f"webhook:{TOKEN}".encode()).hexdigest()
CLAUDE = '''#!{python}
import json, os, sys, time
from pathlib import Path
if sys.argv[1] == "plugin":
    sys.exit()
log = Path(os.environ["HOME"], "runs.jsonl")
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
print(json.dumps({{"type": "result", "is_error": mode == "limit", "result": "Лимит исчерпан" if mode == "limit" else "Внесено 12 записей"}}))
'''


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Stand:
    def __init__(self, home: Path):
        self.home, self.sent, self.webhook, self.update_id = home, [], None, 0
        self.port = free_port()

    async def telegram(self, request: web.Request) -> web.Response:
        if request.path.startswith("/file/"):
            out = BytesIO()
            Image.new("RGB", (60, 80), "white").save(out, "JPEG")
            return web.Response(body=b"broken" if "broken" in request.path else out.getvalue())
        if request.path == "/google":
            return web.json_response({}, status=400 if (self.home / "bad_login").exists() else 200)
        data, method = dict(await request.post()), request.path.rsplit("/", 1)[1]
        result: object = True
        if method == "setWebhook":
            self.webhook = data
        elif method == "getFile":
            result = {"file_id": data["file_id"], "file_unique_id": "u", "file_path": data["file_id"]}
        elif method == "sendMessage":
            self.sent.append(data["text"])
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
            sys.executable, "-m", "laundry_bot", env={
                **os.environ, "HOME": str(self.home), "PATH": f"{claude.parent}:{os.environ['PATH']}",
                "TELEGRAM_TOKEN": TOKEN, "TELEGRAM_API": f"http://127.0.0.1:{api}", "PORT": str(self.port),
                "PUBLIC_HOST": "bot.test", "GOOGLE_LOGIN": login, "SPREADSHEET_ID": "sheet",
                "CLAUDE_CODE_OAUTH_TOKEN": "claude", "GOOGLE_TOKEN_URL": f"http://127.0.0.1:{api}/google",
                "NO_PROXY": "127.0.0.1", **env})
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


async def test_broken_photo_stops_the_batch(stand):
    await stand.start()
    await stand.photo("broken")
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
