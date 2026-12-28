"""Check the infinite-family certificates and both profile counts.
The finite criterion and the limit theorem have paper proofs. This program
tests their counts, not a finite truncation of an infinite solution space.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from verify import ROOT, require, check_basis
from profiles import cuts, weight_vector, canonical
from generate_rays import sources

HEADER = ['arity', 'weights', 'suffix', 'width', 'anchors', 'det_B']
TABLE = ['arity', 'profiles', 'finite_bound', 'infinite_bound', 'undecided',
         'single_pieces', 'single_marked', 'single_unmarked', 'new_markers']


def load_records():
    with (ROOT/'evidence/rays.csv').open(encoding='utf-8-sig', newline='') as f:
        rows = csv.DictReader(f)
        require(rows.fieldnames == HEADER, "ray column names")
        return list(rows)


def matches(b, p):
    shift = len(b) - len(p)
    return shift >= 0 and all(b[shift+i] == shift+x for i, x in enumerate(p))


def validated(rows):
    markers = {}
    for row in rows:
        k, r, s, sign = map(int, (row['arity'], row['suffix'], row['width'], row['det_B']))
        b = tuple(map(int, row['weights'].split()))
        w = tuple(map(int, row['anchors'].split()))
        require(len(b) == len(w)+1 == k and 5 <= k <= 11, "arity")
        require(0 <= r < 2**s and min(w) > 0, "word data")
        require(b == tuple(sorted(b)) and b[-1] == k-1 and
                all(x > i for i,x in enumerate(b[:-1])), "not a single piece")
        require(all(not matches(b, p) and not matches(p, b) for p in markers),
                "duplicate or nested marker")
        # The shorter row is the constant coefficient, followed by four samples.
        for x in (r, (1 << s)+r, (2 << s)+r, (4 << s)+r, (2**29 << s)+r):
            words = (x, *w)
            if x != r:
                require(weight_vector(words) == b, "marker weights")
            dt, db = check_basis(words)
            require(db == sign, "signed B determinant")
            require(dt == sign * (-1)**(sum(weight_vector(words))+k*(k-1)//2),
                    "sign transfer")
        markers[b] = r, s, w, sign
    return markers


def extended_example(b, start, end, p, cert, t):
    """Lift once per preceding entry, then append the canonical remaining rows."""
    offset = end+1-len(p)
    r, s, anchors, _ = cert
    piece = tuple(x-start for x in b[start:end+1])
    require(start <= offset and matches(piece, p), "profile mismatch")
    # The inserted even code at i subsequently acquires i final ones.
    before = tuple(canonical(i, b[i]) for i in range(offset))
    center = tuple((x+1)*2**offset-1 for x in ((1 << (s+t))+r, *anchors))
    after = tuple(canonical(i, b[i]) for i in range(end+1, len(b)))
    return before + center + after


def density(markers):
    a = sum((Fraction(2**(b[0]+1), 4**len(b)) for b in markers), Fraction())
    d = sum((Fraction((b[0]+1)*2**b[0], 4**len(b)) for b in markers), Fraction())
    return a, d, 1-(Fraction(1,4)-d)/(Fraction(1,2)+a)**2


def ballot(n, a):
    if n < 0:
        return 0
    return comb(2*n+a,n) - (comb(2*n+a,n-1) if n else 0)


def by_formula(markers, end):
    """First-piece recursion for avoidance, last-piece recursion for finiteness."""
    cat = [comb(2*n,n)//(n+1) for n in range(end+1)]
    pieces = [0] + [sum(ballot(r-len(p), p[0]) for p in markers) for r in range(1,end+1)]
    avoid = [1]
    finite = [1]
    for n in range(1, end+1):
        avoid.append(sum((cat[k-1]-pieces[k])*avoid[n-k] for k in range(1,n+1)))
        finite.append(cat[n] if n <= 4 else sum(finite[n-3:n]))
        require(0 <= pieces[n] <= cat[n-1] and finite[n] <= avoid[n], "count bounds")
        yield (n, cat[n], finite[n], cat[n]-avoid[n], avoid[n]-finite[n], cat[n-1],
               pieces[n], cat[n-1]-pieces[n], sum(len(p) == n for p in markers))


def all_profiles(n, prefix=()):
    i = len(prefix)
    if i == n:
        yield prefix
    else:
        for x in range(max(i, prefix[-1] if i else 0), n):
            yield from all_profiles(n, prefix+(x,))


def by_lists(markers, end):
    """Direct list traversal. Do not use ballot numbers or Catalan recursion."""
    @lru_cache(None)
    def suffix(b):
        return next((p for p in markers if matches(b, p)), None)

    for n in range(1,end+1):
        counts = Counter()
        for b in all_profiles(n):
            small, marked = True, False
            for l, h in cuts(b):
                piece = tuple(x-l for x in b[l:h+1])
                small &= h < 4 or sum(piece)-len(piece)*(len(piece)-1)//2 <= 2
                marked |= suffix(piece) is not None
            require(not (small and marked), "overlapping certificates")
            counts['total'] += 1
            counts['finite'] += small
            counts['infinite'] += marked
            if l == 0:
                counts['single'] += 1
                counts['covered'] += marked
                counts['new'] += b in markers
        c, f, i, s, t = (counts[k] for k in ('total','finite','infinite','single','covered'))
        yield n, c, f, i, c-f-i, s, t, s-t, counts['new']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help="write the CSV to a new path")
    args = parser.parse_args()
    markers = validated(load_records())
    require(len(markers) == 47, 'marker count')
    for name, text in sources():
        require((ROOT/'lean/WordBases'/name).read_text(encoding='utf-8-sig') == text,
                f"Lean source differs in {name}")
    for p, cert in markers.items():
        # Add a singleton, extend the single piece once, then add a final pair.
        k = len(p)
        b = (0,2)+tuple(2+x for x in p)+(k+3,k+3)
        for t in (0,3,32):
            w = extended_example(b,1,k+1,p,cert,t)
            check_basis(w)
            require(weight_vector(w) == b, "lifting or product")
    data = list(by_formula(markers, 12))
    require(data == list(by_lists(markers, 12)), "ballot and direct counts disagree")
    if args.write:
        with args.write.open("x", encoding="utf-8", newline='') as out:
            tab = csv.writer(out, lineterminator='\n')
            tab.writerows([TABLE,*data])
    else:
        with (ROOT/'evidence/directions.csv').open(encoding="utf-8-sig", newline='') as f:
            tab = csv.reader(f)
            require(next(tab) == TABLE and [tuple(map(int,r)) for r in tab] == data,
                    "table differs")
    a,d,lower = density(markers)
    print(f"{len(markers)} markers, {sum(r[1] for r in data):,} direct profiles, exact counts agree")
    print(f"A = {a}, D = {d}, limiting marked fraction = {lower} ({float(lower):.12%})")
    print("Counts at arity 12:", *data[-1])


if __name__ == '__main__':
    main()
