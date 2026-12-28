"""Frame the fixed-multiplicity note using the same fonts as the companion draft."""
import sys
from pathlib import Path
from pypdf import PdfReader, PdfWriter
import compose

TITLES = [
    "Results",
    "Words and nodes",
    "Cuts and slots",
    "The heavy minor",
    "Integral divisibility",
    "Factorial bound",
    "Second offset bound",
    "Patterns at both ends",
    "Pascal inversion",
    "Excluding outside nodes",
    "One light row",
    "First-cut recurrence",
    "The degree law",
    "A limit law",
    "The extra basis",
    "Enumeration I",
    "Enumeration II",
    "The 22 prefixes",
    "First growth",
    "Closed formulas",
    "Certificates",
    "Scope and references"
]


def build(source, target):
    raw = PdfReader(source)
    if len(raw.pages) != len(TITLES):
        raise ValueError(f'Expected {len(TITLES)} pages, got {len(raw.pages)}')
    out = PdfWriter()
    out.add_metadata({
        '/Title': 'Fixed multiplicity for unimodular bases of binary words',
        '/Author': '', '/Subject': 'Anonymous review draft'
    })
    sections = compose.SECTIONS
    compose.SECTIONS = TITLES
    try:
        for i, page in enumerate(raw.pages):
            box = page.mediabox
            page.merge_page(compose.frame(i, float(box.width), float(box.height)))
            out.add_page(page)
            out.add_outline_item(TITLES[i], i)
    finally:
        compose.SECTIONS = sections
    compose.math_text_maps(out, out)
    out.write(target)
    check = PdfReader(target)
    print(len(check.pages), 'pages,', len(check.outline), 'bookmarks')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('Usage: python -B notes/compose_fixed.py input.pdf output.pdf')
    build(Path(sys.argv[1]), Path(sys.argv[2]))
