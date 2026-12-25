from io import BytesIO

from PIL import Image
from pillow_heif import register_heif_opener

register_heif_opener()


def picture(size=(300, 200), fmt="JPEG", **options) -> bytes:
    out = BytesIO()
    Image.effect_noise(size, 40).convert("RGB").save(out, fmt, **options)
    return out.getvalue()
