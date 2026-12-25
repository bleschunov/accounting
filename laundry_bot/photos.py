"""Приводит присланные картинки к JPEG в правильной ориентации."""

from io import BytesIO
from pathlib import Path

from PIL import Image, ImageOps
from pillow_heif import register_heif_opener

register_heif_opener()  # айфон присылает файлы в HEIC


def save_page(data: bytes, path: Path) -> None:
    with Image.open(BytesIO(data)) as image:
        ImageOps.exif_transpose(image).convert("RGB").save(path, "JPEG", quality=92)
