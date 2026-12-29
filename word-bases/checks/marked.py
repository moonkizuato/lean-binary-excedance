"""Check marked spotted-tiling fibers without Lean or floating-point arithmetic.

Run with Python 3.10 or newer. --native also recompiles marked.cpp and
recomputes the full table through ten positions. The default Python path
uses all ordered pairs through eight positions and checks the reference
coefficients in every row. --write requires --native.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import csv
import io
import os
import subprocess


HERE = Path(__file__).resolve().parent
TABLE = HERE.parent / 'evidence' / 'marked-moments.csv'
FIELDS = ('length', 'strips', 'ordered_pairs', 'sum_vectors', 'max_4_5',
          'twos_4_5', 'common_max', 'common_ties', 'total_max', 'total_ties')


def check(ok, label):
    if not ok:
        raise ValueError(label)


def strips(n):
    """Use separators for the composition and a product for spot locations."""
    if n == 0:
        yield (), 0
        return
    for mask in range(1 << (n - 1)):
        ends = [0] + [i for i in range(1, n) if mask >> (i - 1) & 1] + [n]
        parts = [range(a, b) for a, b in zip(ends, ends[1:])]
        for marks in product(*parts):
            d = [0] * n
            for r, j in zip(parts, marks):
                d[j] = len(r)
            yield tuple(d), len(marks)


def census(n):
    """At fixed target its support determines overlap from total height."""
    inp = tuple(strips(n))
    check(len(inp) == len(dict(inp)), 'digit injectivity')
    out = defaultdict(Counter)
    for a, h in inp:
        for b, t in inp:
            x = tuple(i + j for i, j in zip(a, b))
            out[x][h+t] += 1
    return len(inp), out


def scaled(hist, n, a, b):
    return sum(t * a**h * b**(2*n-h) for h, t in hist.items())


def polynomial(n, a, b):
    """All-two mass after multiplication by b^(2n)."""
    u, v = 1, a*a
    for _ in range(n):
        u, v = v, a*a*(v + 2*b*b*u)
    return u


def triangle(n):
    """Pascal recurrence with one monomer or two colors of domino."""
    a, b = [], [1]
    for _ in range(n):
        c = [0]*(len(b)+1)
        for k, v in enumerate(b):
            c[k] += v
            c[k+1] += v
        for k, v in enumerate(a):
            c[k] += 2*v
        a, b = b, c
    return b


def coefficients(hist, k, shift):
    return sum(v*comb(h-shift, k) for h, v in hist.items())


def references(n):
    c = triangle(n)
    t = [sum(comb(n, i)*c[k-i] for i in range(n+1) if 0 <= k-i <= n)
         for k in range(2*n+1)]
    return c, t


def dominance(n):
    size, out = census(n)
    ref = (2,)*n
    c, t = references(n)
    winners = [set() for _ in c]
    for x, hist in out.items():
        occupied = sum(v != 0 for v in x)
        check(occupied <= n and occupied <= min(hist) <= max(hist) <= n+occupied,
              'occupancy')
        for k, b in enumerate(c):
            v = coefficients(hist, k, occupied)
            check(v <= b, 'common moment')
            if v == b:
                winners[k].add(x)
        # For a fixed support and height histogram this also checks all
        # individual cuts directly, without using the convolution bound.
        for k, b in enumerate(t):
            v = coefficients(hist, k, 0)
            check(v <= b and (v == b) == (x == ref), 'individual moment')
        for a, b in [(1, 1), (5, 4), (3, 2), (2, 1)]:
            val, bound = scaled(hist, n, a, b), polynomial(n, a, b)
            check(val <= bound and (val == bound) == (x == ref), 'tilt')
    for k, win in enumerate(winners):
        expected = {ref, (1, 3), (3, 1)} if (n, k) == (2, 1) else {ref}
        check(win == expected, 'ties')
    if n == 3:
        check(out[(3, 0, 3)] == {2: 2, 4: 2} and out[ref] == {4: 4, 6: 1},
              'counterexample profiles')
    return [n, size, size*size, len(out), max(scaled(h, n, 4, 5) for h in out.values()),
            scaled(out[ref], n, 4, 5), c, list(map(len, winners)), t, [1]*len(t)]


def parse(content):
    reader = csv.reader(io.StringIO(content))
    check(tuple(next(reader)) == FIELDS, 'header')
    rows = []
    for r in reader:
        check(len(r) == len(FIELDS), 'width')
        rows.append(list(map(int, r[:6])) + [list(map(int, s.split())) for s in r[6:]])
    check(len(rows) == 11, 'length range')
    return rows


def verify(rows):
    for n, row in enumerate(rows):
        count = sum(comb(n+h-1, 2*h-1) for h in range(1, n+1)) if n else 1
        check(row[:3] == [n, count, count*count], 'strip counts')
        check(row[4] >= row[5] == polynomial(n, 4, 5), 'tilt at four fifths')
        c, t = references(n)
        check(row[6:] == [c, [3 if n == 2 and k == 1 else 1 for k in range(n+1)],
                          t, [1]*len(t)], 'moment vectors')
        if n <= 8:
            check(dominance(n) == row, 'Python versus reference')
    check(rows[3][4:6] == [32800, 29696], 'failure below one')
    check(rows[-1][2:4] == [45765225, 3535173], 'last row')
    check(sum(r[2] for r in rows) == 53582856, 'pair total')
    check(sum(r[3] for r in rows) == 4327527, 'target total')


def native():
    with TemporaryDirectory(prefix='marked-cuts-') as dest:
        exe = Path(dest) / ('check.exe' if os.name == 'nt' else 'check')
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-pedantic',
                        str(HERE/'marked.cpp'), '-o', str(exe)], check=True)
        return subprocess.check_output([str(exe)]).decode('ascii').replace('\r\n','\n')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--native', action='store_true')
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    if args.write and not args.native:
        ap.error('--write requires --native')
    value = native() if args.native else TABLE.read_text('ascii')
    rows = parse(value)
    verify(rows)
    if args.write:
        TABLE.write_bytes(value.encode('ascii'))
    check(TABLE.read_text('ascii') == value, 'native table')
    print('OK  Python through length 8, 1140575 ordered pairs and 145079 sum vectors.')
    print('OK  Common and total moments, every equality case and four weights >= 1.')
    print('OK  Weight 4/5 at length 3: 32800 > 29696 after clearing denominators.')
    print('OK  All 11 coefficient rows. Table through length 10: 53582856 pairs, 4327527 targets.')
    if args.native:
        print('OK  C++17 regenerated the entire marked-moments.csv table.')


if __name__ == '__main__':
    main()
