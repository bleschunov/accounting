# accounting

Телеграм-бот для прачечной. Присылаешь фото страницы рукописной тетради, бот запускает Claude Code, и записи появляются в гугл-таблице «Журнал прачечной». В ответ приходит короткий отчёт.

## Как устроено

1. Telegram шлёт сообщение на вебхук. Прокси Fly.io будит машину.
2. Бот ждёт 3 секунды, собирает альбом в одну пачку и ставит в очередь. Пачки идут строго по одной.
3. Для пачки запускается `claude -p` в папке `laundry_bot/workdir`. Там только два плагина из [claude-plugins](https://github.com/bleschunov/claude-plugins): скилл `laundry-notebook` и `mcp-google-sheets`. После каждого пробуждения они обновляются с GitHub, поэтому после правки скилла передеплой не нужен.
4. Отчёт или ошибка уходит в чат, фото удаляется. Через 3 минуты без работы бот выходит, и машина засыпает.

Ничего не хранится: ни базы, ни дисков.

| Файл | Что делает |
| --- | --- |
| `laundry_bot/__main__.py` | веб-сервер, засыпание, остановка |
| `laundry_bot/bot.py` | сообщения, пачки, очередь |
| `laundry_bot/session.py` | запуск Claude Code и разбор ответа |
| `laundry_bot/tools.py` | MCP-сервер: показать кусок страницы крупно, посчитать |
| `laundry_bot/guard.py` | хук: не пускает ни в какую таблицу, кроме нашей |

У сессии нет терминала и доступа к файлам, только эти инструменты и Google Таблицы.

## Кто может писать боту

Доступ ограничивает Telegram: @BotFather → Bot Settings → Access → Restrict bot usage. **В самом боте проверки нет.** Если выключить эту настройку, любой сможет править таблицу и тратить лимиты Claude.

## Первая настройка

Нужны `fly`, `gh`, `uv` и `claude`, а также вход в Google через плагин `mcp-google-sheets` ([как войти](https://github.com/bleschunov/claude-plugins#mcp-servers)).

```
git clone https://github.com/bleschunov/accounting && cd accounting
bash scripts/setup.sh
```

Скрипт спросит токены, передаст их в секреты Fly и GitHub и запустит деплой. Дальше каждый пуш в `main` деплоится сам.

| Секрет Fly | Что это |
| --- | --- |
| `TELEGRAM_TOKEN` | токен бота |
| `CLAUDE_CODE_OAUTH_TOKEN` | вход в Claude из `claude setup-token`, живёт год |
| `GOOGLE_LOGIN` | вход в Google из `auth.py export`, в base64 |
| `SPREADSHEET_ID` | ID таблицы |

Сменить любой из них: запустить `scripts/setup.sh` ещё раз.

## Если что-то не так

- `fly logs -a bleschunov-accounting` — логи.
- «Google не принял вход» — войти в Google заново и запустить `scripts/setup.sh`.
- Бот молчит — проверить на [странице деплоев](https://github.com/bleschunov/accounting/actions), что последний прошёл.

## Разработка

```
uv sync
uv run ruff check .
uv run pytest
```

Тесты идут на заглушках, ключи не нужны. Версия Claude Code закреплена в `Dockerfile`.
