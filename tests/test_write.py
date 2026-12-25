"""Инструмент write: что он записывает в таблицу и от чего отказывается."""

import json
import os
from pathlib import Path

import pytest
from aiohttp import web
from google import Google
from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

BOT = Path(__file__).parent.parent / ".lake/build/bin/laundry-bot"
DEC1, DEC5, DEC20, DEC25 = 46357, 46361, 46376, 46381


@pytest.fixture
async def google(tmp_path):
    google = Google()
    google.put("Цены", 4, "Ромашка", DEC1, 60, None, 5000, "Минималку проверить", "ромашка", "Ром.")
    google.put("Цены", 5, "Двор", DEC1, 40, 50)
    google.put("Цены", 6, "Ромашка", DEC20, 70, None, 5000)
    google.put("Журнал", 2, DEC1, "Ромашка", 100, None, None, None, 6000)
    google.put("Журнал", 3, DEC1, "Двор", "?", None, None, None, 1000, None, "Проверить: вес не читается")
    google.put("Журнал", 4, DEC5, "Двор", 95, 298, None, None, 18500, None, "по тетради")
    google.put("Вопросы", 6, 1, "Двор", "Сколько кг 1 декабря?", 25, None, "Есть ответ", "Журнал", DEC25)
    google.put("Вопросы", 7, 2, "Двор", "Вес или сумма?", None, None, "Ждёт ответа", "Журнал", DEC25)
    google.put("Вопросы", 8, 3, "Двор", "Двор — это кто?", "Подтвердилось по тетради: 5 декабря")
    google.put("Вопросы", 9, 4, "Двор", "Цена 40?", "да", "да")
    app = web.Application()
    app.router.add_post("/token", google.token)
    app.router.add_post("/mcp", google.mcp)
    runner = web.AppRunner(app)
    await runner.setup()
    site = web.TCPSite(runner, "127.0.0.1", 0)
    await site.start()
    address = f"http://127.0.0.1:{site._server.sockets[0].getsockname()[1]}"
    login = tmp_path / ".config/google-mcp/login.json"
    login.parent.mkdir(parents=True)
    login.write_text(json.dumps({"client_id": "c", "client_secret": "s", "refresh_token": "r"}))
    server = StdioServerParameters(command=str(BOT), args=["tools"], env={
        "PATH": os.environ["PATH"], "HOME": str(tmp_path), "SPREADSHEET_ID": "sheet", "PAGES_DIR": str(tmp_path),
        "GOOGLE_TOKEN_URL": f"{address}/token", "GOOGLE_SHEETS_URL": f"{address}/mcp", "NO_PROXY": "127.0.0.1"})

    async def write(question=None, **cells):
        cells = [{"cell": f"{name[0].translate(NAMES)}{name[1:]}", "value": value} for name, value in cells.items()]
        async with stdio_client(server) as streams, ClientSession(*streams) as session:
            await session.initialize()
            result = await session.call_tool("write", {"cells": cells} | ({"question": question} if question else {}))
        return result.isError, result.content[0].text

    google.write = write
    yield google
    await runner.cleanup()


# jA5 — Журнал!A5, pA7 — Цены!A7, qA10 — Вопросы!A10
NAMES = str.maketrans({"j": "Журнал!", "p": "Цены!", "q": "Вопросы!"})


async def accepted(google, **cells):
    error, text = await google.write(**cells)
    assert not error, text
    return text


async def refused(google, reason, **cells):
    before = dict(google.cells)
    error, text = await google.write(**cells)
    assert error
    assert "Ничего не записано" in text
    assert reason in text
    assert google.cells == before
    assert not google.writes


async def test_order_is_written(google):
    text = await accepted(google, jA5="05.12.2026", jB5="Ромашка", jC5=294, jE5="=10*200+12*100", jG5=20840)
    assert text == "Записано ячеек: 5"
    assert google.row("Журнал", 5, "ABCDEFG") == [DEC5, "Ромашка", 294, None, "=10*200+12*100", None, 20840]
    assert len(google.writes) == 1


@pytest.mark.parametrize("row", [
    {"jC5": 95, "jD5": 298, "jG5": 18700, "jB5": "Двор"},  # две цены
    {"jB5": "Ромашка", "jG5": 5000},  # минималка
    {"jB5": "Ромашка", "jC5": 10, "jG5": 5000},  # меньше минималки
    {"jB5": "Двор", "jC5": 12.5, "jE5": "=0.5*3", "jG5": 501.5},  # дробные
    {"jB5": "Ромашка", "jA5": "21.12.2026", "jC5": 100, "jG5": 7000}])  # новая цена с 20-го
async def test_matching_sums_are_accepted(google, row):
    await accepted(google, **{"jA5": "05.12.2026"} | row)


@pytest.mark.parametrize("row", [
    {"jB5": "Двор", "jC5": 95, "jD5": 298, "jG5": 18500}, {"jB5": "Двор", "jC5": 95},
    {"jB5": "Кто-то", "jC5": 1, "jG5": 100}, {"jB5": "Двор", "jG5": 100},
    {"jB5": "Двор", "jA5": "30.11.2026", "jC5": 10, "jG5": 400}])
async def test_mismatch_needs_a_yellow_mark(google, row):
    row = {"jA5": "05.12.2026"} | row
    await refused(google, "строка 5", **row)
    await accepted(google, **row, jI5="Проверить: сумма не сходится")


async def test_unreadable_number_is_yellow_itself(google):
    await accepted(google, jA5="05.12.2026", jB5="Двор", jC5="?", jG5=1000)


@pytest.mark.parametrize("cells", [
    {"jC2": ""}, {"jC2": None}, {"jC2": "  "}, {"jB2": "Двор"}, {"jC2": 101}, {"jI4": ""}, {"pC4": 66},
    {"pA5": ""}, {"qC7": "Другой вопрос"}, {"jC2": "?"}])
async def test_old_records_are_kept(google, cells):
    await refused(google, "уже есть запись", **cells)


async def test_human_answer_allows_a_correction(google):
    await accepted(google, question=1, jC3=25, jI3="", jC2=100, jC4=90, jG4=18500, qE6="да")
    assert google.row("Журнал", 3, "CGI") == [25, 1000, None]
    assert google.row("Вопросы", 6, "DE") == [25, "да"]


@pytest.mark.parametrize("question", [2, 3, 4, 99])
async def test_only_a_fresh_human_answer_counts(google, question):
    await refused(google, "уже есть запись", question=question, jC4=90, jG4=18500)


async def test_erasing_is_refused_even_with_an_answer(google):
    await refused(google, "Стереть её нельзя", question=1, jA4="", jB4="")


async def test_human_answers_are_untouchable(google):
    await refused(google, "Вопросы!D6", question=1, qD6=26)


async def test_bot_cannot_answer_for_a_human(google):
    await refused(google, "Подтвердилось", qD7="Вес 90")
    await refused(google, "Подтвердилось", qE7="да")
    await accepted(google, qD7="Подтвердилось по тетради: 20 декабря", qE7="да")
    error, _ = await google.write(question=2, jC2=101)
    assert error


async def test_changed_price_cannot_quietly_break_old_rows(google):
    await refused(google, "строка 2", question=1, pC4=66)
    await accepted(google, question=1, pC4=66, jI2="Проверить: цена изменилась")


@pytest.mark.parametrize("cells", [
    {"jF5": 1}, {"jB1": "Клиент"}, {"jC2002": 5}, {"pA201": "Новый"}, {"pI7": "x"}, {"qF7": "Закрыт"}])
async def test_formulas_and_headers_are_out_of_reach(google, cells):
    await refused(google, "писать нельзя", **cells)


async def test_new_client_and_question_in_one_call(google):
    await accepted(google, pA7="Берег", pB7="01.12.2026", pC7=104, pF7="Цена вычислена из суммы в тетради",
                   jA5="05.12.2026", jB5="Берег", jC5=10, jG5=1040, pH4="Ром., Ромаша", pF4="",
                   qA10=5, qB10="Берег", qC10="Цена 104?", qG10="Цены", qH10="25.12.2026")
    assert google.row("Вопросы", 10, "ABCDEFGH")[5].startswith('=IF(C10="";"";IF(E10="да"')
    assert google.row("Вопросы", 10, "H") == [DEC25]
    assert google.row("Цены", 4, "FH") == [None, "Ром., Ромаша"]


@pytest.mark.parametrize(("cells", "reason"), [
    ({"jA5": "31.02.2026"}, "дата"), ({"jC5": "много"}, "число"), ({"pC7": "?"}, "число"), ({"jZZ5": 1}, "адрес"),
    ({"jC5": "=SUM(A1)"}, "число")])
async def test_nonsense_is_explained(google, cells, reason):
    error, text = await google.write(**cells)
    assert error
    assert reason in text
    assert not google.calls


async def test_half_read_table_is_not_trusted(google):
    google.missing = True
    error, text = await google.write(jA5="05.12.2026", jB5="Двор", jC5="?")
    assert error
    assert "не целиком" in text
    assert not google.writes


async def test_event_stream_answers_are_understood(google):
    google.stream = True
    await accepted(google, jA5="05.12.2026", jB5="Двор", jC5="?")


async def test_expired_login_is_reported(google):
    google.login_ok = False
    error, text = await google.write(jA5="05.12.2026")
    assert error
    assert "Google не принял вход" in text
    assert "short-lived" not in text
