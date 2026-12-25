"""Заглушка Google: таблица в памяти за тем же протоколом, что и настоящий MCP-сервер."""

import json
import re

from aiohttp import web

SHEETS = {"Инструкция": 1, "Вопросы": 2, "Журнал": 3, "Цены": 4, "Итоги": 5}


class Google:
    def __init__(self):
        self.cells: dict[tuple[str, int, int], object] = {}
        self.calls: list[dict] = []
        self.stream = False
        self.missing = False
        self.login_ok = True

    def put(self, sheet: str, row: int, *values) -> None:
        for column, value in enumerate(values):
            if value is not None:
                self.cells[sheet, row, column] = value

    def row(self, sheet: str, row: int, columns: str) -> list:
        return [self.cells.get((sheet, row, ord(column) - 65)) for column in columns]

    @property
    def writes(self) -> list[dict]:
        return [call for call in self.calls if call["name"] != "get_spreadsheet"]

    async def token(self, request: web.Request) -> web.Response:
        assert (await request.post())["grant_type"] == "refresh_token"
        if self.login_ok:
            return web.json_response({"access_token": "short-lived"})
        return web.json_response({"error": "invalid_grant"}, status=400)

    async def mcp(self, request: web.Request) -> web.Response:
        assert request.headers["authorization"] == "Bearer short-lived"
        body = await request.json()
        assert body["method"] == "tools/call"
        call = body["params"]
        assert call["arguments"]["spreadsheetId"] == "sheet"
        self.calls.append(call)
        result = getattr(self, call["name"])(call["arguments"])
        answer = json.dumps({"jsonrpc": "2.0", "id": body["id"], "result": {
            "content": [{"type": "text", "text": json.dumps({"content": result})}]}})
        if self.stream:
            return web.Response(text=f"event: message\ndata: {answer}\n\n", content_type="text/event-stream")
        return web.Response(text=answer, content_type="application/json")

    def get_spreadsheet(self, arguments: dict) -> dict:
        found: dict[str, list] = {}
        for area in arguments["ranges"]:
            sheet, left, top, right, bottom = re.fullmatch(r"(\w+)!([A-Z])(\d+):([A-Z])(\d*)", area).groups()
            columns = range(ord(left) - 65, ord(right) - 64)
            last = max([row for name, row, column in self.cells if name == sheet and column in columns], default=0)
            rows = [{"values": [self.shown(self.cells.get((sheet, row, column))) for column in columns]}
                    for row in range(int(top), min(last, int(bottom or 2001)) + 1)]
            block = {"startRow": int(top) - 1, "startColumn": columns[0]} | ({"rowData": rows} if rows else {})
            found.setdefault(sheet, []).append({key: value for key, value in block.items() if value != 0})
        if self.missing:
            found.pop("Цены")
        return {"sheets": [{"properties": {"title": sheet, "sheetId": SHEETS[sheet]}, "data": data}
                           for sheet, data in found.items()]}

    @staticmethod
    def shown(value) -> dict:
        if value is None:
            return {}
        if isinstance(value, str) and value.startswith("="):
            return {"effectiveValue": {"numberValue": eval(value[1:])}}
        return {"effectiveValue": {"stringValue" if isinstance(value, str) else "numberValue": value}}

    def update_spreadsheet(self, arguments: dict) -> dict:
        names = {number: name for name, number in SHEETS.items()}
        for request in arguments["requests"]:
            update = request["updateCells"]
            assert update["fields"] == "userEnteredValue"
            start = update["start"]
            [[cell]] = [row["values"] for row in update["rows"]]
            place = names[start["sheetId"]], start["rowIndex"] + 1, start["columnIndex"]
            value = next(iter(cell.get("userEnteredValue", {}).values()), None)
            self.cells[place] = value
            if value is None:
                del self.cells[place]
        return {}
