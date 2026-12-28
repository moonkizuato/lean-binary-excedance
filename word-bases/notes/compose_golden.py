"""Frame the cutoff, reflection and concentration papers with anonymous metadata and bookmarks."""
from pathlib import Path
import sys

from pypdf import PdfReader, PdfWriter
import compose

PAPERS = {
    "light-cutoff": [
        "A cutoff for light rows",
        "LIGHT ROW CUTOFF",
        [
            "An effective obstruction",
            "The recurrence",
            "A boundary defect",
            "Divisibility",
            "Power estimates",
            "Localization",
            "Exclusion",
            "Bit length",
            "Verification"
        ]
    ],
    "displaced-reflection": [
        "Displaced reflection and the golden ratio",
        "DISPLACED REFLECTION",
        [
            "The lower bound",
            "Keys and strips",
            "Two reflections",
            "The displacement",
            "Width 305",
            "Marking and recovery",
            "Exponential growth",
            "Rational comparison",
            "Height proportions",
            "Verification"
        ]
    ],
    "pascal-concentration": [
        "Concentration of signed Pascal sums",
        "PASCAL CONCENTRATION",
        [
            "The growth bounds",
            "Keys and scores",
            "Interval concentration",
            "Free strips",
            "Encoding",
            "The two signs",
            "Local recurrence",
            "Split budgets",
            "Equality",
            "Analytic input",
            "Sublevel bound",
            "Small balls",
            "Changing ratios",
            "Order of limits",
            "The constants",
            "Wide intervals",
            "Elementary encoding",
            "Residual separation",
            "Dimer code",
            "Integer certificate",
            "Evidence and sources"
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
        sys.exit('Usage: python -B notes/compose_golden.py input.pdf output.pdf')
    build(Path(sys.argv[1]), Path(sys.argv[2]))
