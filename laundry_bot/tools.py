"""MCP-сервер с двумя узкими инструментами: посмотреть кусок страницы крупно и посчитать.

Благодаря ему сессии Claude не нужны ни терминал, ни доступ к файлам.
"""

import ast
import operator
import os
from io import BytesIO
from pathlib import Path

from mcp.server.fastmcp import FastMCP, Image
from PIL import Image as Pillow

SIDE = 1568  # больше Claude всё равно уменьшает
MAX_ZOOM = 3
OPERATIONS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul, ast.Div: operator.truediv}

server = FastMCP("notebook")


@server.tool()
def look(page: int, left: float = 0, top: float = 0, right: float = 100, bottom: float = 100) -> Image:
    """Показывает страницу тетради или её часть крупно.

    page — номер страницы с 1. Границы в процентах от ширины и высоты: left=0, top=20, right=100, bottom=45
    покажет полосу от 20% до 45% высоты. Чем меньше кусок, тем он крупнее.
    """
    pages = sorted(Path(os.environ["PAGES_DIR"]).glob("page-*.jpg"))
    if not 1 <= page <= len(pages):
        raise ValueError(f"Страницы {page} нет, всего страниц: {len(pages)}")
    if not (0 <= left < right <= 100 and 0 <= top < bottom <= 100):
        raise ValueError("Границы от 0 до 100: left меньше right, top меньше bottom")
    with Pillow.open(pages[page - 1]) as full:
        width, height = full.size
        box = (left * width / 100, top * height / 100, right * width / 100, bottom * height / 100)
        part = full.crop(tuple(round(edge) for edge in box))
    scale = min(SIDE / max(part.size), MAX_ZOOM)
    part = part.resize([max(1, round(side * scale)) for side in part.size], Pillow.Resampling.LANCZOS)
    out = BytesIO()
    part.save(out, "JPEG", quality=88)
    return Image(data=out.getvalue(), format="jpeg")


@server.tool()
def calculate(expressions: list[str]) -> list[str]:
    """Считает примеры, например ["95*40 + 298*50", "(1200-300)/45"]. Можно +, -, *, / и скобки."""
    return [f"{text} = {evaluate(text)}" for text in expressions]


def evaluate(text: str) -> str:
    def value(node):
        if isinstance(node, ast.Constant) and type(node.value) in (int, float):
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -value(node.operand)
        if isinstance(node, ast.BinOp) and type(node.op) in OPERATIONS:
            return OPERATIONS[type(node.op)](value(node.left), value(node.right))
        raise ValueError

    try:
        return f"{round(value(ast.parse(text.strip(), mode='eval').body), 4):.10g}"
    except ZeroDivisionError:
        return "деление на ноль"
    except (ValueError, SyntaxError):
        return "не понял пример, можно числа, +, -, *, / и скобки"


if __name__ == "__main__":
    server.run()
