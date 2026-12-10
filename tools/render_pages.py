#!/usr/bin/env python3
"""Render pages from Ramanujan's Lost Notebook (Narosa 1988) PDF to PNG.

Verified page offset: pdf_index = book_page + 35 (0-based PyMuPDF page index).
Examples:
  Book p. 236 -> pdf_index 271
  Book p. 237 -> pdf_index 272
  Book p. 133 -> pdf_index 168
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Iterable, List, Optional, Tuple

import pymupdf
from PIL import Image, ImageEnhance, ImageOps

DEFAULT_PDF = (
    r"c:\Users\x\Desktop\Srinivasa Ramanujan The Lost Note Book And Other "
    r"Unpublished Papers 1988 New Delhi - Narosa Publishing House .pdf"
)
DEFAULT_OFFSET = 35


def parse_page_specs(specs: Iterable[str]) -> List[int]:
    """Parse integers and inclusive ranges like '236', '133-175'."""
    pages: List[int] = []
    for raw in specs:
        for token in raw.split(","):
            token = token.strip()
            if not token:
                continue
            if "-" in token:
                lo_s, hi_s = token.split("-", 1)
                lo, hi = int(lo_s), int(hi_s)
                if hi < lo:
                    raise ValueError(f"Invalid descending page range: {token}")
                pages.extend(range(lo, hi + 1))
            else:
                pages.append(int(token))
    # Preserve order while deduplicating
    seen = set()
    unique: List[int] = []
    for p in pages:
        if p not in seen:
            seen.add(p)
            unique.append(p)
    return unique


def parse_crop(crop_str: Optional[str]) -> Optional[Tuple[float, float, float, float]]:
    if not crop_str:
        return None
    parts = [float(x.strip()) for x in crop_str.split(",")]
    if len(parts) != 4:
        raise ValueError("--crop must have 4 comma-separated fractions: x0,y0,x1,y1")
    x0, y0, x1, y1 = parts
    if not (0.0 <= x0 < x1 <= 1.0 and 0.0 <= y0 < y1 <= 1.0):
        raise ValueError(f"Invalid fractional crop box: {parts}")
    return (x0, y0, x1, y1)


def enhance_image(img: Image.Image) -> Image.Image:
    """Apply contrast stretch suitable for faint microfilm / scan sheets."""
    rgb = img.convert("RGB")
    stretched = ImageOps.autocontrast(rgb, cutoff=1)
    boosted = ImageEnhance.Contrast(stretched).enhance(1.35)
    sharpened = ImageEnhance.Sharpness(boosted).enhance(1.25)
    return sharpened


def render_pages(
    pdf_path: Path,
    book_pages: List[int],
    out_dir: Path,
    dpi: int = 250,
    offset: int = DEFAULT_OFFSET,
    enhance: bool = False,
    crop: Optional[Tuple[float, float, float, float]] = None,
    suffix: str = "",
) -> List[dict]:
    if not pdf_path.exists():
        raise FileNotFoundError(f"PDF not found: {pdf_path}")

    out_dir.mkdir(parents=True, exist_ok=True)
    doc = pymupdf.open(str(pdf_path))
    total_pages = len(doc)
    results: List[dict] = []

    try:
        for book_page in book_pages:
            pdf_index = book_page + offset
            if not (0 <= pdf_index < total_pages):
                raise IndexError(
                    f"Book page {book_page} -> pdf_index {pdf_index} out of bounds (0..{total_pages - 1})"
                )

            page = doc[pdf_index]
            clip = None
            if crop is not None:
                rect = page.rect
                x0, y0, x1, y1 = crop
                clip = pymupdf.Rect(
                    rect.x0 + x0 * rect.width,
                    rect.y0 + y0 * rect.height,
                    rect.x0 + x1 * rect.width,
                    rect.y0 + y1 * rect.height,
                )

            pix = page.get_pixmap(dpi=dpi, clip=clip)
            out_name = f"p{book_page}{suffix}.png"
            out_path = out_dir / out_name

            if enhance:
                mode = "RGBA" if pix.alpha else "RGB"
                img = Image.frombytes(mode, (pix.width, pix.height), pix.samples)
                img = enhance_image(img)
                img.save(str(out_path))
            else:
                pix.save(str(out_path))

            results.append(
                {
                    "book_page": book_page,
                    "pdf_index": pdf_index,
                    "dpi": dpi,
                    "enhanced": enhance,
                    "crop": list(crop) if crop else None,
                    "width": pix.width,
                    "height": pix.height,
                    "output": str(out_path),
                }
            )
    finally:
        doc.close()

    return results


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Render pages from Ramanujan's Lost Notebook PDF."
    )
    parser.add_argument(
        "--pdf",
        type=Path,
        default=Path(DEFAULT_PDF),
        help="Path to the Lost Notebook PDF.",
    )
    parser.add_argument(
        "--pages",
        nargs="+",
        required=True,
        help="Book page numbers or ranges (e.g. 236 237 or 133-175).",
    )
    parser.add_argument(
        "--dpi",
        type=int,
        default=250,
        help="Rendering DPI (default: 250).",
    )
    parser.add_argument(
        "--offset",
        type=int,
        default=DEFAULT_OFFSET,
        help=f"0-based PDF index offset: pdf_index = book_page + offset (default: {DEFAULT_OFFSET}).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("work/pages"),
        help="Output directory (default: work/pages).",
    )
    parser.add_argument(
        "--enhance",
        action="store_true",
        help="Apply contrast stretch and sharpening for faint microfilm pages.",
    )
    parser.add_argument(
        "--crop",
        type=str,
        default=None,
        help="Optional fractional crop box x0,y0,x1,y1 in [0,1].",
    )
    parser.add_argument(
        "--suffix",
        type=str,
        default="",
        help="Optional filename suffix before .png (e.g. _top, _enh).",
    )
    args = parser.parse_args()

    book_pages = parse_page_specs(args.pages)
    crop = parse_crop(args.crop)
    rendered = render_pages(
        pdf_path=args.pdf,
        book_pages=book_pages,
        out_dir=args.out,
        dpi=args.dpi,
        offset=args.offset,
        enhance=args.enhance,
        crop=crop,
        suffix=args.suffix,
    )
    print(json.dumps({"rendered": rendered}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
