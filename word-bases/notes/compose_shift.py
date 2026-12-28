"""Frame the first-arrival papers with anonymous metadata and bookmarks."""
from pathlib import Path
import sys

from pypdf import PdfReader, PdfWriter
import compose

PAPERS = {
    "first-arrivals": [
        "First arrivals of binary word bases",
        "BINARY WORD BASES",
        [
            "First arrivals",
            "Word coordinates",
            "The bordered matrix",
            "Interlacing keys",
            "Counting the keys",
            "One or two heavy nodes",
            "Exterior nodes",
            "Three heavy rows",
            "Divisibility",
            "A uniform cutoff",
            "Interval certificates",
            "The forty-three ranges",
            "Exhaustion",
            "Worked examples",
            "The mirror construction",
            "Exponential growth",
            "The threshold",
            "Even heavy counts",
            "Odd heavy counts",
            "A shared width",
            "Two enumeration methods",
            "Verification and references"
        ]
    ],
    "arrival-density": [
        "How rare are first arrivals?",
        "DENSITY OF FIRST ARRIVALS",
        [
            "The main bounds",
            "Keys and slack",
            "Sparse relations",
            "Fixed heavy count",
            "Endpoint defects",
            "A light-count obstruction",
            "Comparable binomials",
            "Counting components",
            "A zero sum",
            "Independent choices",
            "An exponential bound",
            "Few heavy rows",
            "Few light rows",
            "Uniform decay",
            "Growth of the total",
            "Scope and references"
        ]
    ]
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
        sys.exit('Usage: python -B notes/compose_shift.py input.pdf output.pdf')
    build(Path(sys.argv[1]), Path(sys.argv[2]))
