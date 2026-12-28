"""Census at fixed multiplicity through eight. Standard library only.

All finite widths below 256 are searched separately. A certificate in
forward differences covers the entire half-line starting at 256. The
independent verifier in fixed_again.py has a different cutoff and does
not import this module. Run without arguments to check the evidence.
"""

import argparse
import csv
import hashlib
import io
import json
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, groupby, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path

sys.dont_write_bytecode = True
from few import ordinary  # noqa: E402
from verify import det, require  # noqa: E402

EVIDENCE = Path(__file__).resolve().parents[1] / "evidence"
BOUND = 8
START = 256
SEED = (1, 4, 4, 4)


def exact(a, b):
    q, r = divmod(a, b)
    require(r == 0 and b > 0, "failed exact division")
    return q


def prefixes(k=BOUND, previous=0, p=(), slots=1):
    """The next binomial factor is at least h+1-len(p)."""
    z = len(p)
    for h in range(max(previous + 1, z + 1), z + k // slots):
        for f in range(1, h + 1 - z):
            new = slots * comb(h + 1 - z, f)
            if new <= k:
                a = p + (h,) * f
                yield a, new
                yield from prefixes(k, h, a, new)


def divisors(h):
    v = lcm(*range(1, h + 2))
    return tuple(i for i in range(1, v + 1) if v % i == 0)


def light_options(p):
    """Test primitivity of the light rows, not just of each row."""
    h, q = p[-1], len(p)
    blocks = []
    for height, g in groupby(p):
        f = len(list(g))
        choices = divisors(height)
        if f == h == q:
            # With h rows and h+1 columns every deleted-column scale
            # divides (h+1)!. The volume is at least C(last,h).
            choices = tuple(t for t in choices if comb(t, h) <= factorial(h + 1))
        blocks.append(combinations(choices, f))
    for part in product(*blocks):
        x = sum(part, ())
        rows = [ordinary(h + 1, b, v - 1) for b, v in zip(p, x)]
        d = 0
        for cols in combinations(range(h + 1), q):
            d = gcd(d, det([[r[j] for j in cols] for r in rows]))
            if d == 1:
                yield x
                break


def cost(n, p):
    q = len(p)
    return prod(n - i - j for i in range(p[-1] + 1 - q) for j in range(q))


def candidates(n, p):
    """Grow a list of holes. Do not prune by divisibility at intermediate steps."""
    q = len(p)
    s, budget = n - q, cost(n, p)
    gaps = [g for g in range(s) if comb(s + 1, g + 1) <= budget]

    def walk(miss, vol, previous):
        i = len(miss)
        if budget % vol == 0:
            d = max(n, s + i)
            yield d, miss + tuple(range(s + i + 1, d + 1))
        top = s + i + 1
        if comb(top, s) > budget:
            return
        den = prod(top - v for v in miss)
        for g in gaps:
            if g < previous:
                continue
            j = g + i + 1
            new = exact(vol * comb(top, j) * prod(j - v for v in miss), den)
            require(new > vol, "volume did not increase at a nonterminal gap")
            if new <= budget:
                yield from walk(miss + (j,), new, g)

    yield from walk((), 1, 0)


@lru_cache(maxsize=120000)
def entry(n, h, x, t):
    return sum((-1) ** j * comb(x, h + 1 - j) * comb(n - j, t) for j in range(h + 1))


def minor(n, p, x, d, holes):
    """Expand at the coordinate pivots after an inverse Pascal transform."""
    if len(holes) > n:
        # Only needed at small widths with many holes.
        absent = set(holes)
        heavy = tuple(y for y in range(1, d + 1) if y not in absent)
        require(len(heavy) == n - len(p), "wrong heavy size")
        rows = [ordinary(n, h, y - 1) for h, y in zip(p + (n - 1,) * len(heavy), x + heavy)]
        return det(rows)
    return det(
        [[entry(n, h, v, j) for j in holes] for h, v in zip(p, x)]
        + [[comb(z, j) for j in holes] for z in range(n + 1, d + 1)]
    )


def solution(n, p, x, d, holes):
    # Terminal padding beyond n is removed before reporting holes.
    end = d
    while end > n and end in holes:
        end -= 1
    offsets = tuple(n - j for j in holes if j <= end)
    require(len(offsets) == len(p) + end - n, "wrong hole count")
    arrival = max(0, end - n, *(v - 1 - h for v, h in zip(x, p)))
    return arrival, x, offsets


def finite_row(n, p, opts):
    wins = []
    tested = 0
    for d, holes in candidates(n, p):
        tested += 1
        for x in opts:
            if abs(minor(n, p, x, d, holes)) == 1:
                wins.append(solution(n, p, x, d, holes))
    require(len(set(wins)) == len(wins), "duplicate solution")
    return tested, tuple(sorted(wins))


def differences(values):
    coeff = []
    while values:
        coeff.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    while len(coeff) > 1 and coeff[-1] == 0:
        coeff.pop()
    return tuple(coeff)


def newton(fn, degree):
    """The degree bound is proved in the paper. Include one extra check."""
    require(degree >= 0, "negative degree")
    out = differences([fn(j) for j in range(START, START + degree + 2)])
    require(len(out) <= degree + 1, "invalid polynomial degree")
    return out


def sign(cs):
    if len(cs) == 1 and abs(cs[0]) <= 1:
        return "unit" if cs[0] else "zero"
    require(abs(cs[0]) >= 2 and all(c * cs[0] >= 0 for c in cs), "undecided polynomial")
    return "excluded"


def falling(n, k):
    return prod(range(n - k + 1, n + 1))


def volume(d, holes):
    top = prod(comb(d, t) for t in holes) * prod(b - a for a, b in combinations(holes, 2))
    return exact(top, prod(falling(d, j) for j in range(len(holes))))


def tail(p, opts):
    """Patterns include terminal holes. Every pruned prefix has a sign proof."""
    q = len(p)
    e = q * (p[-1] + 1 - q)
    r = e if e <= 4 else e + (1 if e < 7 else 2)
    require(START - q >= 2 * r + 1 and r >= q, "range partition")
    digest = hashlib.sha256()
    stats = Counter()
    wins = []

    def record(*args):
        digest.update((json.dumps(args, separators=(",", ":")) + "\n").encode("ascii"))

    gap = newton(lambda n: comb(n - q + 1, r + 1) - cost(n, p), max(e, r + 1))
    require(gap[0] > 0 and min(gap) >= 0, "gap inequality")
    record("gap", gap)

    def walk(seq):
        i = len(seq)
        low = tuple(g + j for j, g in enumerate(seq, 1) if g < r)
        high = tuple(i - j + 2 * r - g for j, g in enumerate(seq, 1) if g >= r)

        def position(n):
            d = n - q + i
            return d, low + tuple(d - b for b in high)

        if i and volume(*position(START)) > cost(START, p):
            # This polynomial is integer valued. See the polynomial
            # division argument in the text. No floating point is used.
            degree = sum(low + high) + len(low) * len(high) - comb(i, 2)
            cs = newton(lambda n: volume(*position(n)) - cost(n, p), max(e, degree))
            if min(cs) >= 0:
                stats["pruned"] += 1
                record("pruned", seq, cs)
                return
        if i < r:
            for a in range(seq[-1] if seq else 0, 2 * r + 1):
                walk(seq + (a,))
            return
        stats["patterns"] += 1
        degree = sum(low + high)
        stats["max_degree"] = max(stats["max_degree"], degree)
        for x in opts:
            cs = newton(lambda n: minor(n, p, x, *position(n)), degree)
            kind = sign(cs)
            stats[kind] += 1
            record(kind, seq, x, cs)
            if kind == "unit":
                require(not low, "unexpected fixed low hole")
                info = solution(START, p, x, *position(START))
                require(info[0] == 0 and len(info[2]) == q, "unexpected late pattern")
                wins.append(info)

    walk(())
    require(len(wins) == len(set(wins)), "duplicate pattern")
    require(
        stats["patterns"] * len(opts) == sum(stats[k] for k in ("zero", "unit", "excluded")),
        "unclassified pattern",
    )
    return r, stats, digest.hexdigest(), tuple(sorted(wins))


def textseq(x):
    return " ".join(map(str, x))


def csv_text(rows):
    buf = io.StringIO(newline="")
    csv.writer(buf, lineterminator="\n").writerows(rows)
    return buf.getvalue()


def json_text(data):
    return json.dumps(data, separators=(",", ":"), ensure_ascii=True) + "\n"


def census(verbose=True):
    finite = [("prefix", "width", "heavy_sets", "light_sets", "initial", "late", "sha256")]
    tails = [
        (
            "prefix",
            "slots",
            "degree",
            "holes",
            "light_sets",
            "pruned",
            "patterns",
            "max_degree",
            "zero",
            "unit",
            "excluded",
            "sha256",
        )
    ]
    pieces = []
    growing = []
    totals = Counter()
    for p, b in prefixes():
        opts = tuple(light_options(p))
        e = len(p) * (p[-1] + 1 - len(p))
        require(b >= e + 1, "slot degree inequality")
        groups = []
        for n in range(p[-1] + 2, START):
            size, wins = finite_row(n, p, opts)
            totals["widths"] += 1
            totals["finite"] += size * len(opts)
            late = sum(a > 0 for a, _, _ in wins)
            initial = len(wins) - late
            require(initial >= b, "loss of an aligned basis")
            if late and initial <= BOUND:
                growing.append((p, n, initial, late, max(w[0] for w in wins)))
            sha = hashlib.sha256(json_text(wins).encode("ascii")).hexdigest()
            finite.append((textseq(p), n, size, len(opts), initial, late, sha))
            if not groups or groups[-1][1] != wins:
                groups.append((n, wins))
        r, st, sha, wins = tail(p, opts)
        totals.update(st)
        require(len(wins) >= b, "loss of an aligned pattern")
        if groups[-1][1] != wins:
            groups.append((START, wins))
        pieces.append(dict(prefix=p, slots=b, intervals=groups))
        tails.append(
            (
                textseq(p),
                b,
                e,
                r,
                len(opts),
                st["pruned"],
                st["patterns"],
                st["max_degree"],
                st["zero"],
                st["unit"],
                st["excluded"],
                sha,
            )
        )
        if verbose:
            print(
                f"{textseq(p):14}  slots={b}  classes={len(groups):2}  tail={len(wins):2}"
                f"  patterns={st['patterns']:3}",
                flush=True,
            )
    require(growing == [(SEED, 8, 8, 1, 1)], "unexpected change through eight")
    require(len(pieces) == 22, "missing prefix")
    print("Finite widths:", totals["widths"], "determinants:", totals["finite"])
    print("Partial patterns pruned:", totals["pruned"], "full patterns:", totals["patterns"])
    print(
        "Polynomial determinants:",
        totals["zero"] + totals["unit"] + totals["excluded"],
        "zero:",
        totals["zero"],
        "unit:",
        totals["unit"],
        "excluded:",
        totals["excluded"],
    )
    print("Only growth at initial count <= 8: 1 4 4 4 7 7 7 7, from 8 to 9 at offset 1.")
    return {
        "fixed-finite.csv": csv_text(finite),
        "fixed-tail.csv": csv_text(tails),
        "fixed-pieces.json": json_text(pieces),
    }


def save_or_check(files, write):
    for name, content in files.items():
        path = EVIDENCE / name
        if write:
            path.write_bytes(content.encode("utf-8"))
        require(path.read_bytes() == content.encode("utf-8"), "evidence mismatch: " + name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="rebuild the three census files")
    args = parser.parse_args()
    save_or_check(census(), args.write)
