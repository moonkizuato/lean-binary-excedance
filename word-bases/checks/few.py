"""Exact one/two classification and constructive witnesses for all other lists.

Run with no arguments to audit the small data.  Try
  python -B checks/few.py --profile 0 2 4 4 4 6 6 --offset 3
for a single profile. Labels and positions start at zero.
"""
import argparse
import csv
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, islice
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
from verify import ROOT, blocks, det, require, triangle

EV = ROOT / 'evidence'


def validate(c):
    n = len(c)
    require(n > 0, 'empty profile')
    for j, h in enumerate(c):
        require(type(h) is int and j <= h < n, f'weight outside [{j}, {n-1}] at position {j}')
        require(j == 0 or c[j-1] <= h, 'weights must be nondecreasing')


def pieces(c):
    """Yield (start, stop, kind). Stops are exclusive."""
    validate(c)
    a = 0
    for j, h in enumerate(c):
        if h != j:
            continue
        if c[a] == j:
            kind = 'equal'
        elif c[a] == a+1 and c[a+1] == j:
            kind = 'twin' if j-a+1 >= 4 else 'triple'
        else:
            kind = 'other'
        yield a, j+1, kind
        a = j+1


def classify(c):
    """3 means at least three, never an exact count of three."""
    kinds = Counter(kind for _, _, kind in pieces(c))
    if kinds['other'] or kinds['triple'] or kinds['twin'] > 1:
        return 3
    return 1+kinds['twin']


def crossings(c):
    for i, h in enumerate(c):
        for j in range(i+1, h+1):
            if c[j] > h:
                yield i, j


def witnesses(c):
    """Return the complete list for 1 or 2, and three examples otherwise."""
    goal = classify(c)
    def assigned(values):
        return tuple(sorted((h, h-i) for i, h in enumerate(values)))
    out = [assigned(c)]
    for i, j in islice(crossings(c), 2):
        v = list(c)
        v[i], v[j] = v[j], v[i]
        out.append(assigned(v))
    if goal == 3 and len(out) == 2:
        # The second aligned solution used the sole swap.
        # Relative (1,2,2) also permits the unaligned codes (2,3,6).
        starts = [a for a, _, kind in pieces(c) if kind == 'triple']
        require(len(starts) == 1, 'missing exceptional triple')
        a = starts[0]
        v = [(h, h-j) for j, h in enumerate(c)]
        v[a:a+3] = [(a+1, 1), (a+2, 0), (a+2, 2)]
        out.append(tuple(sorted(v)))
    require(len(out) == len(set(out)) == goal, 'witness multiplicity')
    return tuple(out)


def profile_counts(n):
    require(n >= 1, 'width must be positive')
    u = 1 << (n-1)
    t = 0 if n < 4 else 1 if n == 4 else (n-2) << (n-5)
    total = comb(2*n, n)//(n+1)
    return total, u, t, total-u-t


def profiles(n, start=0, prev=0):
    if start == n:
        yield ()
        return
    for h in range(max(prev, start), n):
        for tail in profiles(n, start+1, h):
            yield (h,)+tail


def word(h, k, m):
    require(m >= 0 and 0 <= k <= h+m, 'invalid label or offset')
    w = m+h
    return (1 << w)-1 if k == 0 else (1 << (w+1))-1-(1 << (w-k))


@lru_cache(maxsize=1024)
def other_rows(n, m, h, k):
    x = word(h, k, m)
    require(x.bit_count() == m+h and x.bit_length()-x.bit_count() <= 1, 'zero budget')
    return blocks(x, n+m)[m:], triangle(x, n+m)[m:]


def ordinary(n, h, k):
    return [comb(k+1, h+1-j) if j <= h else 0 for j in range(n)]


def certify(c, labels, m):
    n = len(c)
    require(tuple(h for h, _ in labels) == c and len(set(labels)) == n, 'wrong rows')
    xs = tuple(word(h, k, m) for h, k in labels)
    require(len(set(xs)) == n, 'repeated word')
    b, t = zip(*(other_rows(n, m, h, k) for h, k in labels))
    values = (det([ordinary(n, h, k) for h, k in labels]), det(b), det(t))
    require(all(abs(v) == 1 for v in values), 'nonunit witness')
    return xs, values


def check_labels():
    """Read all stored sets, preserving label identities independently of their signs."""
    with (EV/'single-pool.csv').open(encoding='utf-8-sig', newline='') as f:
        pool = {int(r['id']):(int(r['relative_weight']), int(r['zero_height']))
                for r in csv.DictReader(f)}
    require(sorted(pool) == list(range(93)) and len(set(pool.values())) == 93, 'pool')
    ans = defaultdict(set)
    cnt = Counter()
    with (EV/'single-lists.csv').open(encoding='utf-8-sig', newline='') as f:
        for r in csv.DictReader(f):
            tags = tuple(pool[int(x)] for x in r['row_ids'].split())
            c = tuple(h for h, _ in tags)
            require(len(c) == int(r['width']) and int(r['offset']) ==
                    max(0, max(k-h for h, k in tags)), 'catalogue key')
            cnt[c] += 1
            if cnt[c] <= 3:
                ans[c].add(tags)
    require(sum(cnt.values()) == 320072 and len(cnt) == 2055, 'catalogue size')
    return cnt, ans


def reported():
    with (EV/'single-profiles.csv').open(encoding='utf-8-sig', newline='') as f:
        for row in csv.DictReader(f):
            c = tuple(map(int, row['relative_weights'].split()))
            require(len(c) == int(row['width']), 'profile width')
            yield c, tuple(int(row[k]) for k in ('initial', 'stable', 'last_offset'))


def audit(through=10):
    cnt, labels = check_labels()
    stored = dict(reported())
    require(cnt.keys() == stored.keys(), 'profile coverage')
    total = shown = both = small = 0
    for n in range(1, through+1):
        kinds = Counter()
        for c in profiles(n):
            a = classify(c)
            kinds[a] += 1
            total += 1
            sets = witnesses(c)
            if n <= 8:
                initial, stable, last = stored[c]
                require(stable == cnt[c] and min(initial, 3) == min(stable, 3) == a,
                        'wrong multiplicity class')
                if a < 3:
                    require(set(sets) == labels[c] and last == 0, 'incomplete list or late witness')
                    small += 1
            for v in sets:
                if n <= 8:
                    for m in (0, 7):
                        certify(c, v, m)
                        both += 1
                else:
                    require(abs(det([ordinary(n,h,k) for h,k in v])) == 1, 'failed minor')
                shown += 1
        require((sum(kinds.values()), kinds[1], kinds[2], kinds[3]) == profile_counts(n),
                'closed formulas')
        print(n, *profile_counts(n))
    print('Catalogue profiles through width 8:', len(stored))
    print('All one/two catalogues agree, including row labels:', small)
    print('Profiles generated:', total, 'witness sets:', shown)
    print('Ordinary, B and T checks at offsets 0 and 7:', both)
    print('Columns are width, all, exactly one, exactly two, at least three.')


def minors(limit=8):
    """Check the gap and the skipped minor directly, without the determinant identities."""
    tested = 0
    for r in range(1, limit+1):
        for k in combinations(range(r+7), r):
            rows = [[comb(x+1, j+1) for j in range(r+1)] for x in k]
            d = det([row[:-1] for row in rows])
            e = det([row[:-2]+row[-1:] for row in rows])
            excess = sum(k)-r*(r-1)//2
            require((r+1)*e == excess*d and d > 0, 'skipped column')
            if d == 1:
                require(k == tuple(range(r)), 'unit nodes')
            elif d <= r+1:
                require(d == r+1 and k in (tuple(range(1, r+1)), tuple(range(r-1))+(r,)),
                        'volume gap')
            for a,b in ((0,1),(1,2)):
                x = det([[0]*(r-1)+[b,a]]+rows)
                require((r+1)*x == (-1)**(r-1)*d*(b*excess-a*(r+1)), 'light determinant')
            tested += 1
    print('Signed skipped minors and both light rows:', tested)


def csv_text(limit=64):
    lines = ['width,feasible,one,two,at_least_three']
    for n in range(1, limit+1):
        lines.append(','.join(map(str, (n, *profile_counts(n)))))
    return '\n'.join(lines)+'\n'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through', type=int, choices=range(8,13), default=10)
    p.add_argument('--write', type=Path, help='write a fresh table of counts')
    p.add_argument('--profile', type=int, nargs='+')
    p.add_argument('--offset', type=int, default=0)
    args = p.parse_args()
    if args.profile is not None:
        c = tuple(args.profile)
        validate(c)
        print('Profile:', *c)
        print('Pieces (zero-based, exclusive end):', *pieces(c))
        print('Number of sets:', {1:'one', 2:'two', 3:'at least three'}[classify(c)])
        for v in witnesses(c):
            xs, ds = certify(c, v, args.offset)
            print('Words:', *xs, 'ordinary/B/T determinants:', *ds)
        return
    if args.write:
        with args.write.open('x', encoding='utf8', newline='') as f:
            f.write(csv_text())
        return
    require((EV/'few-counts.csv').read_text(encoding='utf-8-sig') == csv_text(), 'CSV table')
    audit(args.through)
    minors()


if __name__ == '__main__':
    main()
