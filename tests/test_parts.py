import json
import os
import subprocess
import sys
from io import BytesIO

import pytest
from PIL import Image

from laundry_bot import tools
from laundry_bot.bot import MESSAGE_LIMIT, split
from laundry_bot.photos import save_page


def picture(size=(300, 200), fmt="JPEG", **options) -> bytes:
    out = BytesIO()
    Image.new("RGB", size, "white").save(out, fmt, **options)
    return out.getvalue()


def test_photo_is_turned_upright(tmp_path):
    exif = Image.Exif()
    exif[0x0112] = 6
    save_page(picture(exif=exif), tmp_path / "page-01.jpg")
    assert Image.open(tmp_path / "page-01.jpg").size == (200, 300)


def test_heic_from_iphone(tmp_path):
    save_page(picture(fmt="HEIF"), tmp_path / "page-01.jpg")
    assert Image.open(tmp_path / "page-01.jpg").format == "JPEG"


def test_look_crops_and_enlarges(tmp_path, monkeypatch):
    monkeypatch.setenv("PAGES_DIR", str(tmp_path))
    save_page(picture((3000, 4000)), tmp_path / "page-01.jpg")
    assert Image.open(BytesIO(tools.look(1).data)).size == (1176, 1568)
    assert Image.open(BytesIO(tools.look(1, 0, 10, 100, 20).data)).size == (1568, 209)
    with pytest.raises(ValueError, match="Страницы 2 нет"):
        tools.look(2)
    with pytest.raises(ValueError, match="Границы"):
        tools.look(1, 50, 0, 40, 100)


@pytest.mark.parametrize(("text", "answer"), [
    ("95*40 + 298*50", "18700"), ("(1200-300)/45", "20"), ("0.1+0.2", "0.3"), ("1/0", "деление на ноль"),
    ("9**9", "не понял"), ("__import__('os')", "не понял"), ("12 кг", "не понял")])
def test_calculate(text, answer):
    assert answer in tools.calculate([text])[0]


@pytest.mark.parametrize(("body", "code"), [
    ({"tool_input": {"spreadsheetId": "ours"}}, 0), ({"tool_input": {"spreadsheetId": "other"}}, 2),
    ({"tool_input": {}}, 2), ("мусор", 2)])
def test_guard_lets_only_our_table(body, code):
    done = subprocess.run([sys.executable, "-m", "laundry_bot.guard"], input=json.dumps(body), text=True,
                          env={**os.environ, "SPREADSHEET_ID": "ours"}, capture_output=True, check=False)
    assert done.returncode == code


def test_long_report_is_split_by_lines():
    text = "\n".join(["строка"] * 2000)
    parts = split(text)
    assert all(len(part) <= MESSAGE_LIMIT for part in parts)
    assert "\n".join(parts) == text
    assert split("а" * 5000) == ["а" * 4096, "а" * 904]
