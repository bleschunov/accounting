"""Веб-сервер бота. Его будит прокси Fly, а без дела он выходит сам, и машина засыпает."""

import asyncio
import base64
import hashlib
import json
import logging
import os
import signal

from aiogram import Bot
from aiogram.client.session.aiohttp import AiohttpSession
from aiogram.client.telegram import TelegramAPIServer
from aiogram.webhook.aiohttp_server import SimpleRequestHandler
from aiohttp import web

from .bot import Worker, make_dispatcher
from .session import GOOGLE_LOGIN

log = logging.getLogger("laundry_bot")

PATH = "/webhook"
IDLE = int(os.environ.get("IDLE_SECONDS", "180"))
FINISH = 280  # kill_timeout в fly.toml — 300 секунд


def write_google_login() -> None:
    """Плагин mcp-google-sheets читает вход из файла: секреты из окружения Claude Code плагинам не передаёт."""
    login = json.loads(base64.b64decode(os.environ["GOOGLE_LOGIN"]))
    GOOGLE_LOGIN.parent.mkdir(parents=True, exist_ok=True)
    GOOGLE_LOGIN.touch(mode=0o600)
    GOOGLE_LOGIN.write_text(json.dumps(login))


def make_bot(token: str) -> Bot:
    if server := os.environ.get("TELEGRAM_API"):  # заглушка в тестах
        return Bot(token, session=AiohttpSession(api=TelegramAPIServer.from_base(server)))
    return Bot(token)


async def wait_until_idle(worker: Worker) -> None:
    while worker.idle_for() < IDLE:
        await asyncio.sleep(1)
    log.info("Работы нет, засыпаю")


async def main() -> None:
    token = os.environ["TELEGRAM_TOKEN"]
    write_google_login()
    bot = make_bot(token)
    worker = Worker(bot)
    # Telegram присылает этот секрет в заголовке, поддельные запросы без него отсекаются
    secret = hashlib.sha256(f"webhook:{token}".encode()).hexdigest()

    app = web.Application()
    SimpleRequestHandler(make_dispatcher(worker), bot, secret_token=secret).register(app, PATH)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", int(os.environ.get("PORT", "8080"))).start()
    if host := os.environ.get("PUBLIC_HOST") or fly_host():
        await bot.set_webhook(f"https://{host}{PATH}", secret_token=secret, allowed_updates=["message"])

    stopping = asyncio.Event()
    for name in (signal.SIGTERM, signal.SIGINT):
        asyncio.get_running_loop().add_signal_handler(name, stopping.set)
    work = asyncio.create_task(worker.work())
    idle, stopped = asyncio.create_task(wait_until_idle(worker)), asyncio.create_task(stopping.wait())
    log.info("Бот запущен")
    await asyncio.wait({idle, stopped}, return_when=asyncio.FIRST_COMPLETED)

    await runner.cleanup()  # новых сообщений не берём: Telegram пришлёт их следующему запуску
    await finish(worker, stopping)
    for task in (work, idle, stopped):
        task.cancel()
    await asyncio.gather(work, idle, stopped, return_exceptions=True)
    await bot.session.close()


async def finish(worker: Worker, stopping: asyncio.Event) -> None:
    """Доделывает начатое. Если машину останавливают, времени на это немного."""
    await asyncio.sleep(1)  # последнее сообщение могло прийти перед самым выходом
    left = FINISH
    while worker.busy:
        if stopping.is_set():
            left -= 1
        if left <= 0:
            await worker.warn_unfinished()
            return
        await asyncio.sleep(1)


def fly_host() -> str | None:
    name = os.environ.get("FLY_APP_NAME")
    return f"{name}.fly.dev" if name else None


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO, format="%(levelname)s %(name)s: %(message)s")
    asyncio.run(main())
