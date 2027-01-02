"""Frame the spotted-tiling papers with anonymous metadata and bookmarks."""
from pathlib import Path
import sys

from pypdf import PdfReader, PdfWriter
import compose

PAPERS = {
    "count-prediction": [
        "Counting three-point exceptions in sums of spotted tilings",
        "PREDICTING THE COUNT",
        [
            "Overview",
            "Two rows and a square test",
            "The counting staircase",
            "The error law",
            "Predicting the count",
            "The price of a perfect fit",
            "A cell and its terminal value",
            "A cycle of twenty-seven cells",
            "A sharp lower bound",
            "Reflection and the median",
            "Rounding at half-integers",
            "All optimal shifts",
            "Five signed errors",
            "The minimax correction",
            "A moving correction",
            "Accumulated changes",
            "Monotone corrections",
            "A cost for improvement",
            "The two turns",
            "The running projection",
            "Optimality for every prefix",
            "An exact price formula",
            "A telescoping error",
            "The harmonic correction",
            "The effect of strict ties",
            "A table of sixty-two decisions",
            "Possible periods",
            "The exact cutoff",
            "Uniqueness across prefixes",
            "Rational thresholds",
            "Summing a whole column",
            "Equality and signed counts",
            "Computing a cost enclosure",
            "A trillion as endpoint",
            "Formalization guide",
            "Context and references"
        ]
    ],
    "two-grid-points": [
        "Two grid points between support transitions in sums of spotted tilings",
        "TWO GRID POINTS",
        [
            "Abstract and grid",
            "Spotted rows and support size",
            "A common advance",
            "Where the predictions disagree",
            "The limiting envelope",
            "Inputs from the cubic bound",
            "Two updates at a cut",
            "The cost of single moves",
            "A shifted estimate for a suffix",
            "Separating small contributions",
            "Paying for the loss",
            "Entering the row",
            "An almost balanced witness",
            "Winning ranks and scores",
            "At a transition",
            "A shift in grid coordinates",
            "A probe near the switch",
            "Two consecutive points",
            "A simultaneous bound",
            "The order of the exceptions",
            "An integer cutoff at rank two",
            "The strict endpoints",
            "A short block in each cell",
            "Counting and selecting",
            "A bounded discrepancy",
            "All limiting values",
            "Computing a strict bracket",
            "A trillion gaps",
            "Independent finite checks",
            "What remains open",
            "Guide to the formal proofs",
            "Context and references"
        ]
    ],
    "cubic-switches": [
        "A cubic length bound for support transitions in sums of spotted tilings",
        "CUBIC SUPPORT BOUND",
        [
            "A cubic length bound",
            "The two rows",
            "A growing sequence of switches",
            "What the bounds measure",
            "The limiting powers",
            "A product bound with room to spare",
            "States at a cut",
            "Counting single-row moves",
            "Two steps at a time",
            "An induction with a reserve",
            "When both links matter",
            "Absorbing the error",
            "The initial state",
            "Attaining the envelope",
            "Why support cannot decrease",
            "Comparing ranks",
            "Finding a switch",
            "The cubic condition",
            "A query at a specified weight",
            "The trillion-site example",
            "Computing a sparse fiber",
            "Independent finite checks",
            "Guide to the formal proof",
            "Scope and references"
        ]
    ],
    "early-frequency": [
        "Frequency and fluctuations of early gap switches",
        "EARLY GAP SWITCHES",
        [
            "Frequency and fluctuations",
            "Two competing gaps",
            "Counting and selection",
            "The limiting laws",
            "One progression per label",
            "A periodic correction",
            "Exact prefix counts",
            "The inverse in one square root",
            "The cells of the count",
            "The discrepancy profile",
            "Sharp envelopes",
            "Density estimates",
            "Testing a cut level",
            "Two ranks for one interval",
            "Uniformity on each cell",
            "Aggregating the errors",
            "Conditioning on a switch",
            "The joint distribution",
            "Paired approximation",
            "All limit values",
            "Worked examples",
            "Distribution checks",
            "The Lean proof map",
            "Scope and references"
        ]
    ],
    "gap-switches": [
        "Gap switches among four-site maximizers",
        "GAP SWITCHES",
        [
            "Overview",
            "Sums of spotted tilings",
            "The input classification",
            "An exact rounding rule",
            "A schedule of changes",
            "Two integer square roots",
            "The offset equation",
            "Which neighboring score is higher?",
            "Motion of the coordinate",
            "An irrational tie",
            "The other root",
            "Counting winners at coexistence",
            "Gaps visited on an interval",
            "Reciprocal spacing and growth",
            "The short interval before the estimate",
            "The shift in reciprocal weight",
            "Two width expansions",
            "Exact inequalities on the integer lattice",
            "Computing the two indices",
            "Two infinite families",
            "A tie between the endpoints",
            "Twenty changes at one length",
            "How to check the results",
            "Scope and references"
        ]
    ],
    "four-sites": [
        "Four-site maximizers in sums of spotted tilings",
        "FOUR-SITE MAXIMIZERS",
        [
            "Overview",
            "What is being maximized?",
            "Four vectors suffice",
            "Where the support changes",
            "Reading the two rows",
            "An exact overlap term",
            "A rounded symmetric witness",
            "Cut the transfer in half",
            "The cost of one-row steps",
            "A lower bound on each factor",
            "One shared loss",
            "From small errors to exact digits",
            "Why equal outer gaps are forced",
            "A bound for long suffixes",
            "Three simultaneous estimates",
            "Excluding larger supports",
            "The second switch",
            "The first residual",
            "The second residual",
            "Return to the reference weight",
            "Two different signs",
            "Rounding and a second kind of tie",
            "Reproducible checks",
            "Proof map and scope"
        ]
    ],
    "transition-shift": [
        "A common shift in the support transitions of spotted tilings",
        "SUPPORT TRANSITIONS",
        [
            "Overview",
            "Weights and transitions",
            "A uniform approximation",
            "The two boundary factors",
            "Integer rounding",
            "State sums",
            "Lost choices at a cut",
            "Two successive steps",
            "Absorbing the losses",
            "The last site",
            "The first site",
            "A finite envelope",
            "Later switches",
            "The exceptional switch",
            "Back to the weight",
            "Choosing a support",
            "The second switch",
            "Rational certificates",
            "Numerical checks",
            "Proof map and scope"
        ]
    ],
    "support-switches": [
        "Successive support sizes in sums of spotted tilings",
        "SUPPORT SIZES",
        [
            "Overview",
            "The finite statement",
            "Two occupied sites",
            "The transfer",
            "Scalar bounds",
            "The uniform estimate",
            "One prescribed support",
            "A rounded construction",
            "The joint limit",
            "The active branches",
            "Which sizes can win",
            "A comparison at half weight",
            "One-sided monotonicity",
            "Existence and uniqueness",
            "Location and error",
            "Effective brackets",
            "Short strips",
            "Checking the full axis",
            "Formal verification",
            "Scope and references"
        ]
    ],
    "sparse-ends": [
        "The first change of maximizer for sums of spotted tilings",
        "THE FIRST CHANGE",
        [
            "Overview",
            "Two competing vectors",
            "Main results",
            "Endpoint transfers",
            "The two outer marks",
            "The light bound",
            "The cost of a positive site",
            "The middle transfer",
            "One-sided middle steps",
            "Three occupied sites",
            "Recursive sums",
            "Cubic estimates",
            "Four or more sites",
            "The last optimal length",
            "The bounded remainder",
            "A single tie in weight",
            "Rational ties",
            "A complete descent",
            "Examples",
            "Formal verification",
            "Evidence and scope"
        ]
    ],
    "marked-cuts": [
        "Marked cuts in pairs of spotted tilings",
        "MARKED CUTS",
        [
            "The sharp threshold",
            "Two statistics",
            "Coefficient bounds",
            "Two endpoints",
            "The split bound",
            "Equality",
            "Cell weights",
            "One lag",
            "Short lengths",
            "Length three",
            "Aligned states",
            "The second digit",
            "Scalar checks",
            "The winner at length three",
            "Two thresholds",
            "Formal proof",
            "Evidence and scope"
        ]
    ],
    "spacing-rates": [
        "Spacing and growth in sums of spotted tilings",
        "SPACING AND GROWTH",
        [
            "The growth formula",
            "Transfer matrices",
            "Operator norms",
            "Global bound",
            "Periodic patterns",
            "Changing the spacing",
            "Stability",
            "The leading factor",
            "Small weights",
            "Even Pascal widths",
            "The improvement",
            "A single spacing test",
            "Finite norm estimates",
            "Separating base and weight",
            "Evidence and scope"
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
    compose.math_text_maps(out, out, small_symbols=(source.stem in ('sparse-ends', 'support-switches', 'transition-shift', 'four-sites', 'gap-switches', 'early-frequency', 'cubic-switches', 'two-grid-points', 'count-prediction')))
    out.write(target)
    check = PdfReader(target)
    print(len(check.pages), 'pages,', len(check.outline), 'bookmarks')


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('Usage: python -B notes/compose_marked.py input.pdf output.pdf')
    build(Path(sys.argv[1]), Path(sys.argv[2]))
