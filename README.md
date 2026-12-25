# accounting

Телеграм-бот для прачечной. Присылаешь фото страницы рукописной тетради, бот запускает Claude Code, и записи появляются в гугл-таблице «Журнал прачечной». В ответ приходит короткий отчёт.

Написан на Lean 4. Логика бота доказана, список теорем ниже.

## Как устроено

1. Telegram шлёт сообщение на вебхук. Прокси Fly.io будит машину.
2. Бот ждёт 3 секунды, собирает альбом в одну пачку и ставит в очередь. Пачки идут строго по одной.
3. Для пачки запускается `claude -p` в папке `workdir`. Там только два плагина из [claude-plugins](https://github.com/bleschunov/claude-plugins): скилл `laundry-notebook` и `mcp-google-sheets`. После каждого пробуждения они обновляются с GitHub, поэтому после правки скилла передеплой не нужен.
4. Отчёт или ошибка уходит в чат, фото удаляется. Через 3 минуты без работы бот выходит, и машина засыпает.

Ничего не хранится: ни базы, ни дисков.

| Файл | Что делает |
| --- | --- |
| `LaundryBot/Queue.lean` | что делать на каждое событие: пачки, очередь, повторы |
| `LaundryBot/Split.lean` | режет длинный отчёт на сообщения |
| `LaundryBot/Calc.lean` | калькулятор в точных дробях |
| `LaundryBot/Crop.lean` | какой кусок страницы показать |
| `LaundryBot/Guard.lean` | хук: не пускает ни в какую таблицу, кроме нашей |
| `LaundryBot/Session.lean` | права сессии Claude и чтение её ответа |
| `LaundryBot/Update.lean` | разбор сообщений Telegram |
| `LaundryBot/Serve.lean`, `Worker.lean`, `Claude.lean`, `Tools.lean`, `Shell.lean` | обвязка: сервер, таймеры, запуск Claude, MCP-сервер, curl и vips |

У сессии нет терминала и доступа к файлам, только эти инструменты и Google Таблицы.

## Что доказано

Доказательства проверяет компилятор: если изменить код так, что теорема перестанет быть верной, бот не соберётся.

| Теорема | Что она гарантирует |
| --- | --- |
| `Queue.sessions_never_overlap` | новая сессия Claude начинается, только когда закончилась прошлая |
| `Queue.first_in_first_out` | пачки идут в том порядке, в каком собрались |
| `Queue.photos_are_conserved` | принятое фото либо обработано, либо ещё в работе, и ровно один раз |
| `Queue.idle_means_done` | бот засыпает, только когда все принятые фото обработаны |
| `Queue.updates_are_admitted_once` | повтор сообщения от Telegram не считается новым фото |
| `Queue.every_album_has_a_timer`, `timer_closes_the_album` | собранная пачка не зависает |
| `Split.split_loses_nothing`, `split_fits` | отчёт доходит целиком, каждая часть влезает в лимит |
| `Calc.parse_follows_grammar` | порядок действий соблюдён |
| `Calc.units_close`, `units_exact` | округление не больше половины четвёртого знака, копейки не теряются |
| `Calc.render_reads_back` | напечатанное неотрицательное число равно посчитанному |
| `Crop.span_inside`, `scale_fits` | кусок страницы не пустой, не выходит за край и не больше нужного |
| `Guard.only_our_table`, `our_table_passes` | хук пропускает только вызовы к таблице из настроек |
| `Session.only_mcp_tools`, `secrets_are_removed` | список разрешений без встроенных инструментов, секреты бота сессии не передаются |
| `Session.report_only_on_success` | ошибка не уйдёт в чат под видом отчёта |

Доказано про решения, а не про внешний мир. На доверии остаются:

- **почерк:** правильно ли Claude прочитал страницу, не проверяет никто, кроме человека;
- **исполнение:** таймеры, потоки, сеть, curl, vips, Claude Code, Telegram, Google и Fly. «Обработано» значит, что сессия закончилась, в том числе неудачей: о ней бот пишет в чат;
- **падение машины:** очередь живёт в памяти. Если машина упадёт, фото надо прислать ещё раз.

Эту часть проверяют сквозные тесты.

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

Нужны [elan](https://github.com/leanprover/elan) (он сам поставит нужный Lean), `uv`, `vips` и кодек HEIC (в Debian и Ubuntu пакеты `libvips-tools` и `libheif-plugin-libde265`).

```
lake build          # собрать и проверить доказательства
uv sync
uv run ruff check .
uv run pytest       # гоняет собранного бота снаружи
```

Тесты написаны на Python и идут на заглушках, ключи не нужны. Версия Lean закреплена в `lean-toolchain`, версия Claude Code — в `Dockerfile`.
