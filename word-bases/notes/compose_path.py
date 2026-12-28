"""Frame the two companion notes with anonymous metadata and bookmarks."""
from pathlib import Path
import sys

from pypdf import PdfReader, PdfWriter
import compose

PAPERS = {
    "interpolation": (
        "A diameter criterion for interpolation by integer-valued polynomials",
        "INTEGER-VALUED POLYNOMIALS",
        [
            "The degree threshold",
            "Pascal completion",
            "Endpoint bounds",
            "Missing points",
            "Common divisors",
            "The diameter estimate",
            "Short chains",
            "Long chains",
            "Sharpness",
            "Verification and references"
        ]),
    "adjacent-layers": (
        "Determinants of binary words on two layers",
        "BINARY EXCEDANCE WORDS",
        [
            "Main results",
            "Word coordinates",
            "One light row",
            "Exterior nodes",
            "The unit list",
            "Adjacent layers",
            "The gap test",
            "Deleting a gap",
            "Counting by size",
            "Partial contractions",
            "The inverse map",
            "A worked example",
            "Enumeration",
            "A limit law",
            "Offsets and scope",
            "Verification and references"
        ])
}


def build(source, target):
    title, heading, sections = PAPERS[source.stem]
    raw = PdfReader(source)
    if len(raw.pages) != len(sections):
        raise ValueError(f'Expected {len(sections)} pages, got {len(raw.pages)}')
    out = PdfWriter()
    out.add_metadata({'/Title': title, '/Author': '', '/Subject': 'Anonymous review draft'})
    previous = compose.SECTIONS
    compose.SECTIONS = sections
    try:
        for i, page in enumerate(raw.pages):
            box = page.mediabox
            page.merge_page(compose.frame(i, float(box.width), float(box.height), heading))
            out.add_page(page)
            out.add_outline_item(sections[i], i)
    finally:
        compose.SECTIONS = previous
    compose.math_text_maps(out, out)
    out.write(target)
    check = PdfReader(target)
    print(len(check.pages), 'pages,', len(check.outline), 'bookmarks')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('Usage: python -B notes/compose_path.py input.pdf output.pdf')
    build(Path(sys.argv[1]), Path(sys.argv[2]))
