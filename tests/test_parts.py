"""Инструменты сессии (через настоящий клиент MCP) и хук."""

import base64
import json
import os
import subprocess
from io import BytesIO
from pathlib import Path

import pytest
from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client
from pictures import picture
from PIL import Image

BOT = Path(__file__).parent.parent / ".lake/build/bin/laundry-bot"


async def call(tool: str, pages: Path, **arguments):
    server = StdioServerParameters(command=str(BOT), args=["tools"],
                                   env={"PAGES_DIR": str(pages), "PATH": os.environ["PATH"]})
    async with stdio_client(server) as streams, ClientSession(*streams) as session:
        await session.initialize()
        assert {tool.name for tool in (await session.list_tools()).tools} == {"look", "calculate", "write"}
        return await session.call_tool(tool, arguments)


@pytest.mark.parametrize(("box", "size"), [
    ({}, (1176, 1568)), ({"top": 10, "bottom": 20}, (1568, 209)),
    ({"left": 99.5, "bottom": 0.5}, (45, 60))])
async def test_look_crops_and_enlarges(tmp_path, box, size):
    (tmp_path / "page-01.jpg").write_bytes(picture((3000, 4000)))
    result = await call("look", tmp_path, page=1, **box)
    assert not result.isError
    assert Image.open(BytesIO(base64.b64decode(result.content[0].data))).size == size


async def test_look_shows_the_asked_part(tmp_path):
    page = Image.new("RGB", (400, 400), "white")
    page.paste("red", (200, 100, 400, 200))
    page.save(tmp_path / "page-01.jpg", quality=95)
    result = await call("look", tmp_path, page=1, left=50, top=25, right=100, bottom=50)
    part = Image.open(BytesIO(base64.b64decode(result.content[0].data)))
    for x, y in [(20, 20), (part.width - 20, part.height - 20)]:
        red, green, blue = part.getpixel((x, y))
        assert red > 200
        assert max(green, blue) < 60


@pytest.mark.parametrize(("arguments", "error"), [
    ({"page": 2}, "Страницы 2 нет"), ({"page": 0}, "Страницы 0 нет"),
    ({"page": 1, "left": 50, "right": 40}, "Границы"), ({"page": 1, "right": 101}, "Границы")])
async def test_look_refuses_nonsense(tmp_path, arguments, error):
    (tmp_path / "page-01.jpg").write_bytes(picture())
    result = await call("look", tmp_path, **arguments)
    assert result.isError
    assert error in result.content[0].text


async def test_calculate(tmp_path):
    cases = {
        "95*40 + 298*50": "18700", "(1200-300)/45": "20", "0.1+0.2": "0.3", "100/3": "33.3333",
        "-2*3": "-6", "10-3-2": "5", "2+2*2": "6", "8/4/2": "1", "-(1+2)*-3": "9", "1-100/3": "-32.3333", "1/3*3": "1",
        "123456789.12*1": "123456789.12", "0-0.5": "-0.5", ".5+1.": "1.5", "2.0500": "2.05",
        "1/0": "деление на ноль", "9**9": "не понял", "__import__('os')": "не понял", "12 кг": "не понял",
        "": "не понял", "1.2.3": "не понял", "(1": "не понял", "2 3": "не понял",
        "(" * 200 + "1" + ")" * 200: "1", "+".join(["1"] * 500): "500"}
    result = await call("calculate", tmp_path, expressions=list(cases))
    answers = [item.text.removeprefix(f"{text} = ") for text, item in zip(cases, result.content, strict=True)]
    assert [answer.split(" пример")[0] for answer in answers] == list(cases.values())


READ, WRITE = (f"mcp__plugin_mcp-google-sheets_google-sheets__{name}" for name in ("get_values", "update_values"))


@pytest.mark.parametrize(("body", "code"), [
    ({"tool_name": READ, "tool_input": {"spreadsheetId": "ours"}}, 0),
    ({"tool_name": READ, "tool_input": {"spreadsheetId": "other"}}, 2),
    ({"tool_name": WRITE, "tool_input": {"spreadsheetId": "ours"}}, 2),
    ({"tool_input": {"spreadsheetId": "ours"}}, 2), ({"tool_name": READ, "tool_input": {}}, 2), ({}, 2), ("мусор", 2)])
def test_guard_only_lets_read_our_table(body, code):
    done = subprocess.run([BOT, "guard"], input=json.dumps(body), text=True,
                          env={**os.environ, "SPREADSHEET_ID": "ours"}, capture_output=True, check=False)
    assert done.returncode == code


def test_guard_refuses_broken_input_and_missing_setting():
    env = {name: value for name, value in os.environ.items() if name != "SPREADSHEET_ID"}
    call = json.dumps({"tool_name": READ, "tool_input": {"spreadsheetId": ""}}).encode()
    assert subprocess.run([BOT, "guard"], input=call, env=env, check=False).returncode == 2
    assert subprocess.run([BOT, "guard"], input=b"\xff\xfe{", env={**env, "SPREADSHEET_ID": "ours"},
                          check=False).returncode == 2
