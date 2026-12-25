"""Запускает одну headless-сессию Claude Code (`claude -p`) по страницам тетради."""

import asyncio
import json
import logging
import os
from pathlib import Path

import aiohttp

log = logging.getLogger(__name__)

GOOGLE_LOGIN = Path.home() / ".config/google-mcp/login.json"
WORKDIR = Path(__file__).parent / "workdir"
PLUGINS = ("laundry-notebook@bleschunov-plugins", "mcp-google-sheets@bleschunov-plugins")
SHEETS = "plugin:mcp-google-sheets:google-sheets"
TIMEOUT = 40 * 60
# Разрешения задаём флагом: из settings.json папки Claude Code берёт их только после ручного подтверждения
SHEETS_TOOLS = ("get_spreadsheet", "get_values", "append_values", "update_values", "update_formulas",
                "update_spreadsheet", "insert_dimension", "batch_clear_values")
ALLOWED = ("mcp__notebook__look", "mcp__notebook__calculate",
           *(f"mcp__plugin_mcp-google-sheets_google-sheets__{name}" for name in SHEETS_TOOLS))
BOT_SECRETS = ("TELEGRAM_TOKEN", "GOOGLE_LOGIN")  # сессии они не нужны

PROMPT = """/laundry-notebook:laundry-notebook Страниц: {count}.{note}

Сессия запущена телеграм-ботом, спросить во время работы некого. Всё неясное записывай в лист «Вопросы».
- Таблица «Журнал прачечной»: spreadsheetId {spreadsheet}. Искать её через Google Drive не нужно.
- Страницы смотри инструментом look, он же показывает любую часть крупно. Файлов и терминала нет.
- Суммы пересчитывай инструментом calculate.
- Отчёт из шага 7 уйдёт сообщением в Telegram: простой текст без Markdown и таблиц."""


class SessionError(Exception):
    """Текст ошибки показываем в чате."""


async def update_plugins() -> None:
    """Подтягивает свежий скилл с GitHub. Не вышло — работаем с тем, что в образе."""
    commands = [("marketplace", "update", "bleschunov-plugins")]
    commands += [("update", plugin, "--scope", "project") for plugin in PLUGINS]
    for command in commands:
        process = await start("plugin", *command, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.STDOUT)
        try:
            output, _ = await asyncio.wait_for(process.communicate(), 60)
        except TimeoutError:
            output = "не дождались ответа".encode()
        finally:
            await stop(process)
        if process.returncode:
            log.warning("claude plugin %s: %s", " ".join(command), output.decode().strip())


async def run(pages: Path, note: str = "") -> str:
    """Возвращает отчёт Claude. При неудаче бросает SessionError."""
    await check_google()
    prompt = PROMPT.format(count=len(list(pages.glob("page-*.jpg"))), spreadsheet=os.environ["SPREADSHEET_ID"],
                           note=f" Подпись к фото: {note}" if note else "")
    process = await start(
        "-p", prompt, "--model", os.environ.get("CLAUDE_MODEL", "opus"), "--setting-sources", "project",
        "--mcp-config", ".mcp.json",  # с этим флагом первый ход ждёт, пока подключатся все серверы
        "--tools", "", "--allowedTools", ",".join(ALLOWED), "--permission-mode", "dontAsk",
        "--permission-prompts", "none", "--output-format", "stream-json", "--verbose",
        extra_env={"PAGES_DIR": str(pages)}, stdout=asyncio.subprocess.PIPE, limit=64 * 1024 * 1024)
    try:
        async with asyncio.timeout(TIMEOUT):
            result = await read_result(process.stdout)
            await process.wait()
    except TimeoutError:
        raise SessionError(f"Claude не закончил за {TIMEOUT // 60} минут") from None
    finally:
        await stop(process)
    if result is None:
        raise SessionError(f"Claude завершился без ответа, код {process.returncode}")
    if result.get("is_error") or not result.get("result"):
        raise SessionError(result.get("result") or f"Claude остановился: {result.get('subtype')}")
    log.info("Сессия %s: ходов %s, отказов %s", result.get("session_id"), result.get("num_turns"),
             [denial.get("tool_name") for denial in result.get("permission_denials", [])])
    return result["result"]


async def check_google() -> None:
    """MCP-сервер Google отвечает «подключён» и без входа, поэтому вход проверяем сами."""
    login = json.loads(GOOGLE_LOGIN.read_text())
    url = os.environ.get("GOOGLE_TOKEN_URL", "https://oauth2.googleapis.com/token")
    try:
        async with (aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20)) as http,
                    http.post(url, data={**login, "grant_type": "refresh_token"}) as response):
            if response.status == 200:
                return
            log.error("Google отказал: %s", await response.text())
    except (aiohttp.ClientError, TimeoutError) as error:
        raise SessionError("Google не отвечает") from error
    raise SessionError("Google не принял вход, нужно войти заново и запустить scripts/setup.sh")


async def read_result(stream: asyncio.StreamReader) -> dict | None:
    result = None
    async for line in stream:
        try:
            event = json.loads(line)
        except ValueError:
            log.info("claude: %s", line.decode(errors="replace").strip())
            continue
        if event.get("subtype") == "init":
            check_servers(event)
        elif event.get("type") == "result":
            result = event
    return result


def check_servers(event: dict) -> None:
    servers = {server["name"]: server["status"] for server in event.get("mcp_servers", [])}
    log.info("MCP: %s", servers)
    if servers.get(SHEETS) in (None, "failed", "needs-auth"):
        raise SessionError("Google Таблицы не подключились")


async def start(*args: str, extra_env: dict | None = None, **kwargs) -> asyncio.subprocess.Process:
    env = {name: value for name, value in os.environ.items() if name not in BOT_SECRETS}
    env |= {"DISABLE_AUTOUPDATER": "1", **(extra_env or {})}
    return await asyncio.create_subprocess_exec("claude", *args, cwd=WORKDIR, env=env,
                                                stdin=asyncio.subprocess.DEVNULL, **kwargs)


async def stop(process: asyncio.subprocess.Process) -> None:
    if process.returncode is not None:
        return
    process.terminate()
    try:
        await asyncio.wait_for(process.wait(), 10)
    except TimeoutError:
        process.kill()
        await process.wait()
