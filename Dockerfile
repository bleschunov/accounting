FROM debian:trixie-slim AS build
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl git
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh \
    | sh -s -- -y --default-toolchain none
ENV PATH=/root/.elan/bin:$PATH
WORKDIR /src
COPY lean-toolchain lakefile.toml lake-manifest.json ./
RUN lean --version
COPY Main.lean ./
COPY LaundryBot LaundryBot
# Вместе со сборкой проверяются и все доказательства
RUN lake build && strip .lake/build/bin/laundry-bot

# Python нужен не боту, а входу в Google: auth.py из плагина mcp-google-sheets
FROM python:3.13-slim-trixie

# libde265 — кодек для HEIC с айфона
RUN apt-get update \
    && apt-get install -y --no-install-recommends \
        ca-certificates curl git libheif-plugin-libde265 libvips-tools \
    && rm -rf /var/lib/apt/lists/*
COPY --from=ghcr.io/astral-sh/uv:0.11 /uv /usr/local/bin/uv

ARG CLAUDE_VERSION=2.1.358
RUN curl -fsSL https://claude.ai/install.sh | bash -s ${CLAUDE_VERSION}

ENV PATH=/root/.local/bin:$PATH \
    UV_PYTHON_DOWNLOADS=never UV_LINK_MODE=copy LANG=C.UTF-8

WORKDIR /app
COPY workdir workdir

# Два плагина только для папки, где запускается Claude. Последняя строка заранее скачивает
# зависимости auth.py; входа в Google при сборке нет, поэтому ошибка там ожидаема
RUN cd workdir \
    && claude plugin marketplace add bleschunov/claude-plugins \
    && claude plugin install laundry-notebook@bleschunov-plugins --scope project \
    && claude plugin install mcp-google-sheets@bleschunov-plugins --scope project \
    && claude plugin list \
    && (uv run --quiet --script "$(find /root/.claude/plugins/cache -path '*mcp-google-sheets*' -name auth.py | head -1)" status >/dev/null 2>&1 || true)

COPY --from=build /src/.lake/build/bin/laundry-bot /usr/local/bin/laundry-bot

CMD ["laundry-bot"]
