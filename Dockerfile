FROM python:3.13-slim

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl git \
    && rm -rf /var/lib/apt/lists/*
COPY --from=ghcr.io/astral-sh/uv:0.11 /uv /usr/local/bin/uv

ARG CLAUDE_VERSION=2.1.358
RUN curl -fsSL https://claude.ai/install.sh | bash -s ${CLAUDE_VERSION}

ENV PATH=/app/.venv/bin:/root/.local/bin:$PATH \
    PYTHONPATH=/app PYTHONUNBUFFERED=1 PYTHONDONTWRITEBYTECODE=1 \
    UV_PYTHON_DOWNLOADS=never UV_LINK_MODE=copy LANG=C.UTF-8

WORKDIR /app
COPY pyproject.toml uv.lock ./
RUN uv sync --frozen --no-dev --no-cache

COPY . .

# Два плагина только для папки, где запускается Claude. Последняя строка заранее скачивает
# зависимости auth.py; входа в Google при сборке нет, поэтому ошибка там ожидаема
RUN cd laundry_bot/workdir \
    && claude plugin marketplace add bleschunov/claude-plugins \
    && claude plugin install laundry-notebook@bleschunov-plugins --scope project \
    && claude plugin install mcp-google-sheets@bleschunov-plugins --scope project \
    && claude plugin list \
    && (uv run --quiet --script "$(find /root/.claude/plugins/cache -path '*mcp-google-sheets*' -name auth.py | head -1)" status >/dev/null 2>&1 || true)

CMD ["python", "-m", "laundry_bot"]
