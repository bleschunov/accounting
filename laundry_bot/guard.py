"""Хук Claude Code: разрешает работать только с одной таблицей, той, что в SPREADSHEET_ID.

Вход в Google открывает все таблицы аккаунта, а сессия идёт без присмотра.
Код 2 запрещает вызов, поэтому при любой ошибке выходим с ним.
"""

import json
import os
import sys


def main() -> None:
    try:
        allowed = os.environ["SPREADSHEET_ID"]
        asked = json.load(sys.stdin)["tool_input"].get("spreadsheetId")
    except Exception as error:  # noqa: BLE001 — любая ошибка должна запрещать вызов
        sys.exit(refuse(f"Проверка таблицы не сработала: {error!r}"))
    if asked != allowed:
        sys.exit(refuse(f"Можно работать только с таблицей {allowed}"))


def refuse(reason: str) -> int:
    print(reason, file=sys.stderr)
    return 2


if __name__ == "__main__":
    main()
