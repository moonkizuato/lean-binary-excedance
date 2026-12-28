"""Alternative, standard-library proof check for fixed-pieces.json.

No code is imported from the first implementation. Construct light row
quotients with the integer Euclidean algorithm. Generate actual heavy
nodes and test the determinant after an n-column transform, with the
external nodes kept as rows. From width 128 on, expand polynomials with
integer coefficients and clear the varying volume denominators. Compare
full solution lists, including arrival offsets and all node labels.
"""

import csv
import hashlib
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path


def check(x, reason):
    if not x:
        raise ArithmeticError(reason)


def prefixes():
    out = {}
    for q in range(1, 8):
        for p in combinations_with_replacement(range(1, 8), q):
            if any(h <= i for i, h in enumerate(p)):
                continue
            mass = prod(h + 1 - i for i, h in enumerate(p))
            repeated = prod(factorial(f) for f in Counter(p).values())
            if mass <= 8 * repeated:
                check(mass % repeated == 0, "slot divisor")
                out[p] = mass // repeated
    return out


def coefficient(h, w, j):
    return comb(w, h + 1 - j) if h >= j else 0


def eliminate(r, bank):
    """Pivot a primitive row by integer column operations. Discard its pivot."""
    if gcd(*r) != 1:
        return None
    r = list(r)
    steps = []
    for j in range(1, len(r)):
        while r[j]:
            q = r[0] // r[j]
            r[0], r[j] = r[j], r[0] - q * r[j]
            steps.append((j, q))
    check(abs(r[0]) == 1, "primitive row pivot")
    changed = {}
    for key, y in bank.items():
        v = list(y)
        for j, q in steps:
            v[0], v[j] = v[j], v[0] - q * v[j]
        changed[key] = v[1:]
    return changed


def lights(p):
    M = lcm(*range(1, p[-1] + 2))
    bank = {
        (h, w): [coefficient(h, w, j) for j in range(p[-1] + 1)]
        for h in set(p)
        for w in range(1, M + 1)
        if lcm(*range(1, h + 2)) % w == 0
    }

    def walk(X, tail, B):
        h = tail[0]
        for (height, w), r in B.items():
            if height != h:
                continue
            if len(tail) == 1:
                if gcd(*r) == 1:
                    yield X + (w,)
                continue
            keep = {pair: v for pair, v in B.items() if pair > (h, w)}
            sub = eliminate(r, keep)
            if sub is not None:
                yield from walk(X + (w,), tail[1:], sub)

    return tuple(walk((), p, bank))


CUT = 128


def budget(n, p):
    return prod(factorial(i + len(p)) // factorial(i) for i in range(n - p[-1], n - len(p) + 1))


def nodes(s, Q):
    """Keep selected nodes. Complete their tail as tightly as possible."""

    def step(a, D):
        left = s + 1 - len(a)  # a starts with a virtual node zero
        if not left:
            if Q % D == 0:
                yield a[1:]
            return
        v = a[-1] + 1
        while D <= Q:
            yield from step(a + (v,), D)
            # Lift the entire consecutive tail [v, v+left) by one.
            # Products against every fixed node telescope, including 0.
            u = D * prod(v + left - x for x in a)
            D, r = divmod(u, prod(v - x for x in a))
            check(r == 0, "heavy shift")
            v += 1

    yield from step((0,), 1)


@lru_cache(maxsize=100000)
def low(n, h, w, j):
    return sum((-1) ** i * coefficient(h, w, i) * comb(n - i, j) for i in range(h + 1))


def unit(rows):
    # Elementary integer row operations. Every pivot of a unit must be +-1.
    a = [list(v) for v in rows]
    for i, r in enumerate(a):
        for t in range(i + 1, len(a)):
            v = a[t]
            while v[i]:
                d = r[i] // v[i]
                for k in range(i, len(r)):
                    r[k], v[k] = v[k], r[k] - d * v[k]
        if abs(r[i]) != 1:
            return False
    return True


def finite(n, p, opts):
    """Invert only the n-square Pascal matrix. Keep the outside rows."""
    winners = []
    trials = 0
    for H in nodes(n - len(p), budget(n, p)):
        trials += 1
        cols = sorted(set(range(1, n + 1)).difference(H))
        ext = [[comb(v, j) * comb(v - j - 1, n - j) for j in cols] for v in H if v > n]
        check(len(cols) == len(p) + len(ext), "outside block size")
        holes = tuple(n - j for j in range(1, max(n, H[-1]) + 1) if j not in H)
        for x in opts:
            rows = [[low(n, h, w, j) for j in cols] for h, w in zip(p, x)]
            if unit(rows + ext):
                a = max(0, H[-1] - n, *(w - h - 1 for h, w in zip(p, x)))
                winners.append((a, x, holes))
    return trials, tuple(sorted(winners))


# Dense integer coefficient lists, ascending powers of X = N-CUT.
# The zero polynomial is the empty tuple. The order of the operations
# here differs from evaluation and finite differences in the first check.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(p, q):
    a = list(p) if len(p) >= len(q) else list(q)
    for i, b in enumerate(q if len(p) >= len(q) else p):
        a[i] += b
    return trim(a)


def times(p, k):
    return tuple(x * k for x in p) if k else ()


def mul(p, q):
    if not p or not q:
        return ()
    if len(p) == 1:
        return times(q, p[0])
    if len(q) == 1:
        return times(p, q[0])
    a = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        if u:
            for j, v in enumerate(q):
                a[i + j] += u * v
    return tuple(a)


def product_poly(items):
    a = (1,)
    for y in items:
        a = mul(a, y)
    return a


@lru_cache(maxsize=2048)
def falling(b, k):
    check(k >= 0 and b >= k, "order")
    return product_poly((b - j, 1) for j in range(k))


def positive(v):
    return v and v[0] > 0 and min(v) >= 0


def tail_factors(p):
    q = len(p)
    s = CUT - q
    qpoly = product_poly(falling(CUT - i, q) for i in range(p[-1] - q + 1))
    check(qpoly[0] == budget(CUT, p), "cost polynomial")
    for r in range(q, s // 2):
        if positive(add(falling(s + 1, r + 1), times(qpoly, -factorial(r + 1)))):
            return r, qpoly
    raise ArithmeticError("gap range")


def large_volume(q, arr, poly):
    """Use the hole formula with all denominators present, including variable ones."""
    d = CUT - q + len(arr)
    top = (1,)
    den = 1
    ts = []
    for j, (g, slope) in enumerate(arr, 1):
        t = g + j
        k = d - t if slope else t
        top = mul(top, falling(d, k))
        den *= factorial(k)
        for v, z in ts:
            top = mul(top, (t - v, 1) if slope != z else (t - v,))
        ts.append((t, slope))
    bottom = times(product_poly(falling(d, i) for i in range(len(ts))), den)
    return positive(add(top, mul(bottom, times(poly, -1))))


def determinant(rows):
    # Expanding a sparse row first costs one sign that is immaterial here.
    width = len(rows)
    check(width and all(len(r) == width for r in rows), "square")
    memo = {0: (1,)}
    for row in sorted(rows, key=lambda r: sum(bool(c) for c in r)):
        nxt = {}
        for j, p in enumerate(row):
            if not p:
                continue
            bit = 1 << j
            for mask, v in memo.items():
                if mask & bit:
                    continue
                new = mask | bit
                sign = -1 if (mask >> (j + 1)).bit_count() % 2 else 1
                t = mul(v, p)
                nxt[new] = add(nxt.get(new, ()), t if sign == 1 else times(t, sign))
        memo = {m: v for m, v in nxt.items() if v}
        if not memo:
            return ()
    return memo[(1 << width) - 1]


@lru_cache(maxsize=120000)
def light_poly(h, w, high, t, scale):
    # high = True denotes the hole N-t. Otherwise t is the hole itself.
    out = ()
    for j in range(h + 1):
        r = t - j if high else t
        a = coefficient(h, w, j)
        if r < 0 or not a:
            continue
        den = factorial(r)
        check(scale % den == 0, "light denominator")
        out = add(out, times(falling(CUT - j, r), (-1) ** j * a * (scale // den)))
    return out


def outside_poly(a, high, t, scale):
    # Original heavy node N+a after the n-square transform, a>0.
    if high:
        den = factorial(a + t)
        check(scale % den == 0, "upper outside denominator")
        return times(falling(CUT + a, a + t), comb(a + t - 1, t) * (scale // den))
    den = factorial(t) * factorial(a - 1)
    check(scale % den == 0, "lower outside denominator")
    return times(mul(falling(CUT + a, t), falling(CUT + a - t - 1, a - 1)), scale // den)


def shift(p, d):
    return tuple(
        sum(comb(i, j) * c * d ** (i - j) for i, c in enumerate(p) if i >= j)
        for j in range(len(p))
    )


def reject(p, scale, count):
    # Verify every integer in an initial segment if coefficients have
    # mixed signs. Move the origin until the sign is determined forever.
    check(len(p) > 1 or abs(p[0]) >= 2 * scale, "constant scale")
    offset = 0
    while True:
        if p[0] < 0:
            p = times(p, -1)
        if p[0] >= 2 * scale and min(p) >= 0:
            break
        step = offset + 1
        for u in range(step):
            v = 0
            for c in reversed(p):
                v = v * u + c
            check(v % scale == 0 and abs(v) != scale, "exceptional unit")
        p = shift(p, step)
        offset += step
    count["translated"] += int(offset > 0)
    count["points"] += offset
    return offset


def tail(p, opts):
    q = len(p)
    s = CUT - q
    r, poly = tail_factors(p)
    alphabet = tuple((a, 0) for a in range(r)) + tuple((s - b, 1) for b in range(r, -1, -1))
    count = Counter()
    wins = []

    def tree(path, start):
        if path and large_volume(q, path, poly):
            count["pruned"] += 1
            return
        if len(path) < r:
            for t in range(start, len(alphabet)):
                tree(path + (alphabet[t],), t)
            return
        count["full"] += 1
        holes = [g + i for i, (g, _) in enumerate(path, 1)]
        ext = [v - CUT for v in range(CUT + 1, s + r + 1) if v not in holes]
        peak = max(ext, default=0)
        columns = []
        for v, (_, high) in zip(holes, path):
            if v > CUT:
                check(high, "moving boundary")
                continue
            if high:
                t = CUT - v
                columns.append((True, t, factorial(t + peak)))
            else:
                columns.append((False, v, factorial(v) * factorial(max(0, peak - 1))))
        denom = prod(c[2] for c in columns)
        others = [[outside_poly(a, *col) for col in columns] for a in ext]
        for x in opts:
            rows = [[light_poly(h, w, *col) for col in columns] for h, w in zip(p, x)]
            z = determinant(rows + others)
            count["trials"] += 1
            if not z:
                count["zero"] += 1
                continue
            if z[0] < 0:
                z = times(z, -1)
            if z == (denom,):
                check(not ext and all(k for k, t, m in columns), "unexpected outside unit")
                a = max(0, *(w - h - 1 for h, w in zip(p, x)))
                wins.append((a, x, tuple(t for k, t, m in columns)))
                count["unit"] += 1
            else:
                reject(z, denom, count)
                count["excluded"] += 1

    tree((), 0)
    return r, tuple(sorted(wins)), count


def canonical(items):
    return tuple((a, tuple(x), tuple(b)) for a, x, b in items)


def stamp(wins):
    return hashlib.sha256(
        (json.dumps(wins, separators=(",", ":")) + "\n").encode("ascii")
    ).hexdigest()


def main():
    base = Path(__file__).resolve().parents[1] / "evidence"
    data = json.loads((base / "fixed-pieces.json").read_text(encoding="utf-8"))
    table = {tuple(obj["prefix"]): obj for obj in data}
    expect = prefixes()
    check(len(table) == len(data) == 22 and set(table) == set(expect), "prefix catalogue")
    with (base / "fixed-finite.csv").open(encoding="utf-8", newline="") as src:
        rows = list(csv.DictReader(src))
    stored = {(tuple(map(int, d["prefix"].split())), int(d["width"])): d for d in rows}
    check(len(stored) == len(rows) == sum(256 - max(p) - 2 for p in expect), "finite ledger")
    total = Counter()
    changes = []
    for p in sorted(expect):
        intervals = table[p]["intervals"]
        check(table[p]["slots"] == expect[p] and intervals[0][0] == p[-1] + 2, "slots or start")
        check(
            all(a < b and u != v for (a, u), (b, v) in zip(intervals, intervals[1:])),
            "redundancy",
        )
        check(intervals[-1][0] <= CUT, "late change point")
        opts = lights(p)
        r, final, stats = tail(p, opts)
        check(final == canonical(intervals[-1][1]), ("unbounded mismatch", p))
        check(stats["trials"] == stats["zero"] + stats["unit"] + stats["excluded"], "coverage")
        total.update(stats)
        for n in range(p[-1] + 2, 256):
            d = stored[p, n]
            w = canonical(next(v for start, v in reversed(intervals) if start <= n))
            if n < CUT:
                number, actual = finite(n, p, opts)
                total["finite"] += number * len(opts)
                check(number == int(d["heavy_sets"]), ("heavy enumeration", p, n))
            else:
                actual = final
            check(actual == w, ("piece mismatch", p, n))
            a = sum(k == 0 for k, _, _ in w)
            check(
                (str(a), str(len(w) - a), str(len(opts)), stamp(w))
                == (d["initial"], d["late"], d["light_sets"], d["sha256"]),
                ("ledger", p, n),
            )
            if a <= 8 and a < len(w):
                changes.append((p, n, a, len(w)))
        print(
            " ".join(map(str, p)).ljust(14),
            f"r={r:2}  patterns={stats['full']:3}"
            f"  determinants={stats['trials']:5}  units={len(final):2}",
            flush=True,
        )
    check(changes == [((1, 4, 4, 4), 8, 8, 9)], "unexpected growth")
    print("Direct finite determinants:", total["finite"])
    print("Pruned:", total["pruned"], "full patterns:", total["full"])
    print(
        "Polynomial determinants:",
        total["trials"],
        "zero:",
        total["zero"],
        "unit:",
        total["unit"],
        "excluded:",
        total["excluded"],
    )
    print("Translated:", total["translated"], "extra integer evaluations:", total["points"])
    print(
        "All 22 prefixes and 5504 finite list signatures agree. Symbolic coverage from width 128."
    )


if __name__ == "__main__":
    main()
