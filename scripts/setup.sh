#!/usr/bin/env bash
# Передаёт секреты в Fly и GitHub. Запускать на своём компьютере: bash scripts/setup.sh
# Значения вводятся вслепую, никуда не записываются и уходят в fly и gh через stdin.
set -euo pipefail

APP=bleschunov-accounting
REPO=bleschunov/accounting
AUTH=https://raw.githubusercontent.com/bleschunov/claude-plugins/master/plugins/mcp-google-sheets/auth.py

for tool in fly gh uv claude; do
  command -v "$tool" >/dev/null || { echo "Не хватает программы: $tool"; exit 1; }
done
fly auth whoami >/dev/null 2>&1 || fly auth login
gh auth status >/dev/null 2>&1 || gh auth login

echo "1/4. Google: беру вход, сохранённый плагином mcp-google-sheets"
uv run --quiet --script "$AUTH" status
google=$(uv run --quiet --script "$AUTH" export | base64 | tr -d '\n')

echo "2/4. Telegram: токен бота от @BotFather."
echo "     Сначала включи в BotFather: Bot Settings → Access → Restrict bot usage."
read -rsp "     Токен: " telegram; echo

echo "3/4. Claude: сейчас откроется вход. Войди в тот аккаунт, от имени которого должен работать бот,"
echo "     и скопируй токен, который появится в конце."
claude setup-token
read -rsp "     Токен: " claude_token; echo

echo "4/4. Таблица «Журнал прачечной»"
read -rp "     Ссылка: " link
sheet=$(printf '%s' "$link" | sed -nE 's#.*/spreadsheets/d/([A-Za-z0-9_-]+).*#\1#p')

telegram=$(printf '%s' "$telegram" | tr -d '[:space:]')
claude_token=$(printf '%s' "$claude_token" | tr -d '[:space:]')
for value in "$google" "$telegram" "$claude_token" "$sheet"; do
  [ -n "$value" ] || { echo "Одно из значений пустое, ничего не отправлено"; exit 1; }
done

printf '%s\n' "GOOGLE_LOGIN=$google" "TELEGRAM_TOKEN=$telegram" \
  "CLAUDE_CODE_OAUTH_TOKEN=$claude_token" "SPREADSHEET_ID=$sheet" | fly secrets import --stage -a "$APP"
fly tokens create deploy -a "$APP" --name github-actions --expiry 8760h | gh secret set FLY_API_TOKEN -R "$REPO"
gh workflow run deploy.yml -R "$REPO"
echo "Готово. Деплой идёт: https://github.com/$REPO/actions"
