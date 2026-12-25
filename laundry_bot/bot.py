"""Телеграм-бот: собирает фото в пачки, по одной отдаёт их Claude и присылает отчёт."""

import asyncio
import logging
import shutil
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

from aiogram import Bot, Dispatcher, F, Router
from aiogram.enums import ChatType
from aiogram.exceptions import TelegramAPIError
from aiogram.types import LinkPreviewOptions, Message

from . import session
from .photos import save_page

log = logging.getLogger(__name__)

ALBUM_PAUSE = 3  # альбом приходит отдельными сообщениями, ждём, пока он закончится
MAX_FILE = 20 * 1024 * 1024  # больше Telegram ботам не отдаёт
MESSAGE_LIMIT = 4096

router = Router()


@dataclass
class Batch:
    chat_id: int
    messages: list[Message] = field(default_factory=list)
    timer: asyncio.Task | None = None


class Worker:
    """Одна очередь на всех: две сессии разом испортили бы таблицу."""

    def __init__(self, bot: Bot):
        self.bot = bot
        self.collecting: dict[int, Batch] = {}
        self.queue: asyncio.Queue[Batch] = asyncio.Queue()
        self.current: Batch | None = None
        self.last_activity = time.monotonic()
        self.plugins_updated = False

    @property
    def busy(self) -> bool:
        return bool(self.collecting or self.current or not self.queue.empty())

    def idle_for(self) -> float:
        return 0 if self.busy else time.monotonic() - self.last_activity

    def add(self, message: Message) -> None:
        batch = self.collecting.setdefault(message.chat.id, Batch(message.chat.id))
        batch.messages.append(message)
        if batch.timer:
            batch.timer.cancel()
        batch.timer = asyncio.create_task(self.close(batch))

    async def close(self, batch: Batch) -> None:
        await asyncio.sleep(ALBUM_PAUSE)
        del self.collecting[batch.chat_id]
        waiting = self.current or not self.queue.empty()
        self.queue.put_nowait(batch)
        await self.say(batch.chat_id, f"Принято фото: {len(batch.messages)}. " + (
            "Сначала закончу предыдущие." if waiting else "Напишу, когда внесу в таблицу."))

    async def work(self) -> None:
        while True:
            self.current = await self.queue.get()
            try:
                await self.process(self.current)
            except Exception:
                log.exception("Пачка не обработана")
                await self.say(self.current.chat_id, "Не получилось: внутренняя ошибка бота. Пришлите фото ещё раз.")
            finally:
                self.current = None
                self.last_activity = time.monotonic()

    async def process(self, batch: Batch) -> None:
        pages = Path(tempfile.mkdtemp(prefix="pages-"))
        try:
            batch.messages.sort(key=lambda message: message.message_id)
            for number, message in enumerate(batch.messages, 1):
                file = message.document or message.photo[-1]
                try:
                    data = await self.bot.download(file.file_id)
                    await asyncio.to_thread(save_page, data.read(), pages / f"page-{number:02}.jpg")
                except (OSError, ValueError, TelegramAPIError):
                    log.exception("Фото %s не открылось", number)
                    await self.say(batch.chat_id, f"Фото {number} не открылось, ничего не внесено. "
                                                  "Пришлите все фото ещё раз.")
                    return
            if not self.plugins_updated:
                await session.update_plugins()
                self.plugins_updated = True
            note = "; ".join(message.caption for message in batch.messages if message.caption)
            try:
                report = await session.run(pages, note)
            except session.SessionError as error:
                log.error("Сессия не удалась: %s", error)
                report = f"Не получилось: {error}\n\nЧасть записей могла попасть в таблицу. " \
                         "Фото можно прислать ещё раз: повторы не внесутся."
            await self.say(batch.chat_id, report)
        finally:
            shutil.rmtree(pages, ignore_errors=True)

    async def say(self, chat_id: int, text: str) -> None:
        for part in split(text):
            try:
                await self.bot.send_message(chat_id, part, link_preview_options=LinkPreviewOptions(is_disabled=True))
            except TelegramAPIError:
                log.exception("Сообщение не отправлено")

    async def warn_unfinished(self) -> None:
        """Машину останавливают, а работа не закончена."""
        batches = [*self.collecting.values(), *([self.current] if self.current else [])]
        while not self.queue.empty():
            batches.append(self.queue.get_nowait())
        for chat_id in {batch.chat_id for batch in batches}:
            await self.say(chat_id, "Сервер перезапускается, работа прервана. Пришлите фото ещё раз: "
                                    "то, что уже внесено, не повторится.")


def split(text: str) -> list[str]:
    """Режет длинный отчёт по строкам под лимит Telegram."""
    parts = []
    while len(text) > MESSAGE_LIMIT:
        cut = text.rfind("\n", 1, MESSAGE_LIMIT)
        cut = cut if cut > 0 else MESSAGE_LIMIT
        parts.append(text[:cut])
        text = text[cut:].lstrip("\n")
    return [*parts, text] if text.strip() else parts


@router.message(F.photo | F.document.mime_type.startswith("image/"))
async def on_photo(message: Message, worker: Worker) -> None:
    if message.document and (message.document.file_size or 0) > MAX_FILE:
        await message.answer("Файл больше 20 МБ, Telegram не отдаёт такие ботам. Пришлите поменьше.")
        return
    worker.add(message)


@router.message(F.chat.type == ChatType.PRIVATE)
async def on_other(message: Message, worker: Worker) -> None:
    worker.last_activity = time.monotonic()
    await message.answer("Пришлите фото страницы тетради, внесу записи в «Журнал прачечной». "
                         "Лучше файлом: так почерк читается точнее. Можно несколько страниц сразу.")


def make_dispatcher(worker: Worker) -> Dispatcher:
    dispatcher = Dispatcher(worker=worker)
    dispatcher.include_router(router)
    return dispatcher
