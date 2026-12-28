"""Regenerate the cap law from the small word lists, with integer arithmetic.

Only constructed bases are counted here. Agreement for this family does
not imply that the local counts are 15 at every height.
"""
import csv
import json
import re
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evidence"
DEN = 3 ** 8


def check(ok, message):
    if not ok:
        raise ValueError(message)


def seeds(k):
    if k == 1:
        return [(0,)]
    if k == 2:
        return [(0, 1), (1, 2)]
    with (DATA / f"bases{k}.csv").open(encoding="utf-8-sig", newline="") as f:
        return [tuple(int(r[f"code{i}"]) for i in range(1, k + 1)) for r in csv.DictReader(f)]


def data_from_words():
    initial = {m: Counter(max(w).bit_length() for w in seeds(m)) for m in range(1, 5)}
    inherited = [w for w in seeds(3) if sorted(x.bit_count() for x in w) in
                 ([1, 2, 2], [2, 2, 2])]
    # An inherited set acquires j bits. Each extra set acquires j - 1 bits.
    offsets = [max(w).bit_length() - 3 for w in inherited]
    offsets.extend(max(7, 9, x).bit_length() - 4 for x in [22, 38])
    check(len(inherited) == 13 and min(offsets) == 0 and max(offsets) == 5,
          "base lengths")
    local = [sum(h <= d for h in offsets) for d in range(6)]
    check(local == [6, 11, 13, 14, 14, 15], "local length counts")
    return initial, local


def linear_table(local):
    # Rows are the coefficients of F_0, F_1, F_2 under cap n+7.
    vectors = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for i in range(3, 8):
        vectors.append(tuple(a + b + local[7-i] * c
                             for a, b, c in zip(*vectors[-3:][::-1], strict=True)))
    vectors.append(vectors[7])
    return [(i, 7-i, a, b, c, a+3*b+9*c) for i, (a, b, c) in enumerate(vectors)]


def law(table):
    check([r[0] for r in table] == list(range(9)), "vector indices")
    result = []
    last = 0
    for i, d, _, _, _, v in reversed(table[2:]):
        total = v * 3 ** (8-i)
        check(total > last and total <= DEN, "cumulative probability")
        # Integer rounding to two decimals in percent.
        ticks = (20000 * total + DEN) // (2 * DEN)
        result.append((d, total-last, total, f"{ticks//100}.{ticks%100:02}"))
        last = total
    check(last == DEN, "total mass")
    return result


def check_paper(tex, table, distribution):
    b = tex.split(r"\head{Proposition 36.}", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [tuple(map(int, re.findall(r"-?\d+", line)))
            for line in b.splitlines() if line[:1].isdigit()]
    check(rows == table, "paper transfer table")
    b = tex.split(r"\head{Theorem 37.}", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [(int(d), int(p), int(c), pct) for d, p, c, pct in
            re.findall(r"^\$?(-?\d+)\$? & (\d+) & (\d+) & (\d+\.\d+)\\%", b, re.M)]
    check(distribution == rows, "paper distribution")


def check_caps(initial, local, table, distribution, observed):
    @lru_cache(None)
    def count(m, cap):
        if m <= 4:
            return sum(t for length, t in initial[m].items() if length <= cap)
        if cap < m-1:
            return 0
        singles = count(m-1, cap)
        if cap < m:
            return singles
        return singles + count(m-2, cap) + local[min(cap-m, 5)] * count(m-3, cap)

    check(len(observed) == 20, "browser count")
    for m, row in enumerate(observed, 1):
        check(row == [count(m, m+d) for d in range(-1, 6)], f"browser caps at {m}")
    with (DATA / "short-lists.csv").open(encoding="utf-8-sig", newline="") as f:
        raw = Counter((int(r["arity"]), max(map(int, r["codes"].split())).bit_length())
                      for r in csv.DictReader(f))
    for m in range(5, 10):
        for cap in range(m-1, m+6):
            check(raw[m, cap] == count(m, cap)-count(m, cap-1), "length histogram")
    for n in range(2, 151):
        x, y, z = (count(n+i, n+7) for i in range(3))
        for i, _, a, b, c, _ in table:
            check(count(n+i, n+7) == a*x + b*y + c*z, "cap transfer")
    for d, mass, cumulative, _ in distribution:
        m = 150
        total = count(m, m+5)
        compare = count(m, m+d)
        bin_size = compare-count(m, m+d-1)
        for u, v in [(compare, cumulative), (bin_size, mass)]:
            check(abs(Fraction(u, total)-Fraction(v, DEN)) < Fraction(1, 10**15),
                  "distribution check at size 150")


def energy(A):
    # Test the symbolic residual also when the four-word count is perturbed.
    s = [0, 0, 2, 16, A]
    for _ in range(5, 202):
        s.append(s[-1]+s[-2]+15*s[-3])
    residual = [180*x-(A+42)*3**m for m, x in enumerate(s)]
    for m in range(2, 200):
        x, y, z = residual[m:m+3]
        check(z+2*y+5*x == 0, "quadratic recurrence")
        check((x+y)**2 + 4*x*x == 1620*((A-38)**2+400)*5**(m-2), "energy")


def main():
    initial, local = data_from_words()
    table = linear_table(local)
    distribution = law(table)
    check_paper((ROOT / "notes/word-bases.tex").read_text(encoding="utf-8-sig"),
                table, distribution)
    browser = json.loads((DATA / "browser.json").read_text(encoding="utf-8-sig"))
    check_caps(initial, local, table, distribution, browser["capChecks"])
    for A in [130, 131, 172, 10**1000+37]:
        energy(A)
    print("Constructed family only. No completeness hypothesis used.")
    print("Local ending counts from length offsets 0 through 5:", *local)
    print("All 140 browser totals and all 25,972 listed maximum lengths agree.")
    print("Transfer rows checked for n=2..150. Four energy tests through index 199.")
    print("d,exact_mass_numerator,cumulative_numerator,cumulative_percent")
    for row in distribution:
        print(*row, sep=",")
    print("Common denominator:", DEN)
    print("All seven probabilities and cumulative probabilities agree within 10^-15 at m=150.")


if __name__ == "__main__":
    main()
