"""Generate and verify the rational series for exact counts 1 through 8.

A profile query returns all labels when there are at most eight initial
solutions, including the ninth in the exceptional family. A lower bound
is reported explicitly when the small catalogue does not apply.
"""

import argparse
import csv
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm

sys.dont_write_bytecode = True
from few import certify, pieces, profiles, reported, word  # noqa: E402
from fixed import EVIDENCE, csv_text, json_text, require, save_or_check  # noqa: E402


@lru_cache(maxsize=1)
def data():
    return {
        tuple(row["prefix"]): row["intervals"]
        for row in json.loads((EVIDENCE / "fixed-pieces.json").read_bytes())
    }


def local(p, n, m):
    """Return rows of (arrival,light nodes,N minus every missing node)."""
    if not p:
        return [(0, (), ())]
    table = data()[p]
    return [
        item for item in next(row for start, row in reversed(table) if start <= n) if item[0] <= m
    ]


def resolve(c, m=0):
    """List every label tuple (relative weight, ones before the zero), or None if >8 initially."""
    require(type(m) is int and m >= 0, "bad offset")
    if not c:
        return ((),)
    segments = []
    initial_size = 1
    for start, stop, _ in pieces(c):
        n = stop - start
        p = tuple(t - start for t in c[start:stop] if t < stop - 1)
        if p and p not in data():
            return None
        rows = local(p, n, m + start)
        initial_size *= len(local(p, n, start)) if m else len(rows)
        if initial_size > 8:
            return None
        labels = []
        for _, x, b in rows:
            d = n + len(b) - len(p)
            absent = {n - t for t in b}
            heavy = [i - 1 for i in range(1, d + 1) if i not in absent]
            k = [i - 1 for i in x] + heavy
            require(
                len(k) == n and all(z <= m + h for z, h in zip(k, c[start:stop])), "bad decoding"
            )
            labels.append(tuple(zip(c[start:stop], k)))
        segments.append(labels)
    return tuple(tuple(v for seg in order for v in seg) for order in product(*segments))


def omega(k):
    d = 2
    cnt = 0
    while k > 1:
        while k % d == 0:
            cnt += 1
            k //= d
        d += 1
    return cnt


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    while len(c) > 1 and not c[-1]:
        c.pop()
    return c


def add(a, b):
    c = [0] * max(len(a), len(b))
    for row in (a, b):
        for j, x in enumerate(row):
            c[j] += x
    while len(c) > 1 and not c[-1]:
        c.pop()
    return c


def den(t):
    return [comb(t, j) * (-2) ** j for j in range(t + 1)]


@lru_cache(maxsize=600)
def head(n, m):
    """All whole profiles with small counts. Empty width is excluded."""
    out = Counter()
    if not n:
        return out
    out[1] = 1
    for p in data():
        if p[-1] + 2 <= n:
            k = len(local(p, n, m))
            if k <= 8:
                out[k] += 1
    return out


def head_num(k, m):
    top = max(v[-1][0] for v in data().values())
    v = [head(i, m)[k] - head(i - 1, m)[k] for i in range(1, top + 1)]
    return add([0] + v, [0])


def formula(R, o):
    """For all n >= deg(R)-o give the polynomial P with [z^n]F = 2^n P(n)."""
    p = [0]
    for j, v in enumerate(R):
        t = [Fraction(v, factorial(o) * 2**j)]
        for h in range(1, o + 1):
            t = mul(t, [h - j, 1])
        p = add(p, t)
    scale = lcm(*(a.denominator for a in p))
    return {
        "numerator": R,
        "order": o + 1,
        "start": len(R) - 1 - o,
        "polynomial": [int(a * scale) for a in p],
        "divisor": scale,
    }


def series():
    out = []
    num = {}
    for k in range(1, 9):
        o = omega(k)
        A = head_num(k, 1)
        B = head_num(k, 0)
        if k == 1:
            num[k] = [1, -1]
        else:
            R = [0]
            for a in range(2, k + 1):
                if k % a == 0:
                    R = add(R, mul(mul(head_num(a, 1), num[k // a]), den(omega(a) - 1)))
            num[k] = R
        first = num[k]
        if k == 8:
            first = add(first, [0] * 8 + mul([1, -1], den(o)))
        else:
            require(A == B, "unexplained head correction")
        out.append(
            {
                "k": k,
                "head": A,
                "head_zero": B,
                "positive": formula(num[k], o),
                "zero": formula(first, o),
            }
        )
    return out


def coeff(F, n):
    o = F["order"] - 1
    if n >= F["start"]:
        v = sum(a * n**i for i, a in enumerate(F["polynomial"])) * (1 << n)
        z, b = divmod(v, F["divisor"])
        require(b == 0, "noninteger coefficients")
        return z
    return sum(
        c * comb(n - i + o, o) * (1 << (n - i)) for i, c in enumerate(F["numerator"]) if i <= n
    )


def convolution(nmax=128):
    """Compute using actual offsets, without rational generating functions."""
    tab = [[[0] * 9 for _ in range(nmax + 1)] for m in range(2)]
    for m in range(2):
        tab[m][0][1] = 1
    for n in range(1, nmax + 1):
        for m in (0, 1):
            for r in range(1, n + 1):
                for a, h in head(r, m).items():
                    # Every suffix after a positive cut has a positive offset.
                    for b in range(1, 8 // a + 1):
                        tab[m][n][a * b] += h * tab[1][n - r][b]
    return tab


def verify_series(nmax=128):
    rows = series()
    tab = convolution(nmax)
    for entry in rows:
        k = entry["k"]
        for j, name in enumerate(("zero", "positive")):
            F = entry[name]
            P = F["polynomial"]
            require(len(P) == omega(k) + 1 and P[-1] > 0, "degree")
            start = F["start"]
            require(0 < start <= 16, "onset range")
            n = start - 1
            require(
                sum(a * n**i for i, a in enumerate(P)) * (1 << n) != F["divisor"] * tab[j][n][k],
                "nonsharp onset",
            )
            for n in range(nmax + 1):
                require(coeff(F, n) == tab[j][n][k], "first-cut convolution")
        a, b = entry["zero"], entry["positive"]
        require(
            Fraction(a["polynomial"][-1], a["divisor"])
            == Fraction(b["polynomial"][-1], b["divisor"]),
            "leading coefficient",
        )
        print(
            f"k={k}  positive polynomial {b['polynomial']} / {b['divisor']}  from n={b['start']}"
        )
    csvrows = [
        (
            "width",
            "feasible",
            "one",
            "two",
            "three",
            "four",
            "five",
            "six",
            "seven",
            "eight_zero",
            "eight_positive",
            "growing",
        )
    ]
    for n in range(nmax + 1):
        a, b = tab[0][n], tab[1][n]
        require(
            a[1:8] == b[1:8] and a[8] - b[8] == (0 if n < 8 else 2 ** max(n - 9, 0)),
            "growth formula",
        )
        if n >= 6:
            require(
                a[1:4] == [1 << (n - 1), (n - 2) << (n - 5), (n - 4) << (n - 6)], "prior formulas"
            )
        csvrows.append((n, comb(2 * n, n) // (n + 1), *a[1:], b[8], a[8] - b[8]))
    return tab, {"fixed-series.json": json_text(rows), "fixed-counts.csv": csv_text(csvrows)}


def audit_raw(tab, through=10):
    prior = dict(reported())
    raw = defaultdict(set)
    with (EVIDENCE / "single-pool.csv").open(encoding="utf-8-sig") as f:
        pool = {
            int(r["id"]): (int(r["relative_weight"]), int(r["zero_height"]))
            for r in csv.DictReader(f)
        }
    with (EVIDENCE / "single-lists.csv").open(encoding="utf-8-sig") as f:
        for r in csv.DictReader(f):
            labs = tuple(pool[int(i)] for i in r["row_ids"].split())
            c = tuple(h for h, _ in labs)
            if prior[c][0] <= 8:
                raw[c].add((int(r["offset"]), labs))
    total = checked = small = 0
    for n in range(1, through + 1):
        cp = [Counter(), Counter()]
        for c in profiles(n):
            total += 1
            zero = resolve(c, 0)
            one = resolve(c, 1)
            for m, out in enumerate((zero, one)):
                if out and len(out) <= 8:
                    cp[m][len(out)] += 1
                if n <= 8:
                    base, stable, last = prior[c]
                    require(
                        (len(out or ()) if out and len(out) <= 8 else 9)
                        == min(9, (base, stable)[m]),
                        "prior multiplicity",
                    )
                    if base <= 8:
                        require(
                            last <= 1 and set(out) == {w for r, w in raw[c] if r <= m},
                            "prior labels",
                        )
                if out:
                    require(len(set(out)) == len(out), "repetition")
                    for v in out:
                        certify(c, v, m)
                        checked += 1
            if zero:
                small += 1
                require(one and set(zero) <= set(one), "nonmonotone list")
        for m in (0, 1):
            require(
                [cp[m][k] for k in range(1, 9)] == tab[m][n][1:], "all profiles vs convolution"
            )
    print(
        f"All {len(prior)} earlier profiles through width 8 agree. Complete lists for each small class."
    )
    print(
        f"Widths 1..{through}: {total} profiles, {small} with <=8 initial sets, {checked} checks in B, T and ordinary coordinates."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="rebuild the rational series and counts"
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--profile", type=int, nargs="+")
    group.add_argument("--width", type=int)
    parser.add_argument("--offset", type=int, default=0)
    args = parser.parse_args()
    m = args.offset
    if m < 0:
        parser.error("offset must be nonnegative")
    if args.profile is not None:
        c = tuple(args.profile)
        rows = resolve(c, m)
        if rows is None:
            print("At least nine solutions. No truncated list is returned.")
            return
        print(f"{len(rows)} unordered bases at offset {m}")
        for labels in rows:
            print("Labels:", *(k for h, k in labels))
            if m + len(c) <= 512:
                print("Codes:", *(word(h, k, m) for h, k in labels))
    elif args.width is not None:
        if not 0 <= args.width <= 10000:
            parser.error("display range: 0 to 10000")
        for info in series():
            F = info["positive" if m else "zero"]
            print(info["k"], coeff(F, args.width))
    else:
        tab, files = verify_series()
        audit_raw(tab)
        save_or_check(files, args.write)


if __name__ == "__main__":
    main()
