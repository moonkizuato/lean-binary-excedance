"""Reciprocal grid certificates for two sums of spotted tilings.

Run without arguments to check the stored tables and independent calculations.
The rank-two count uses strict endpoints. The large-rank test is sufficient.
All decisions in this file are made with integers or exact rational numbers.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
from math import isqrt
from random import Random

import cubic_switches as old
import four_sites as four


START = 675_000_001
FIRST = 67_500
DEFAULT = 10**12+1
MAX_N = 10**200
MAX_RANK = 4096
PREFIX = (0, 2, 4, 7, 9, 11, 14, 16, 18, 20, 22, 25, 28, 30,
          32, 34, 36, 39, 42, 44, 46, 48, 50, 53, 55, 57, 60, 62)
RANKS = (2, 3, 4, 5, 8, 10, 14, 16, 20, 24, 30, 32, 40, 50, 54, 64,
         85, 100, 113, 150, 200, 256, 309, 310)
LENGTHS = (START, START+1, START+2, START+3, 675020001, 675020002,
           675040002, 675040004, 675040005, 675054001, 675520103, 675540110,
           10**9, 10**10, 10**11, 10**12, DEFAULT, 10**15, 10**18+1,
           10**24+1, 10**30, 10**60+1, 10**120+1, 10**200)
ORDINALS = (1, 2, 3, 4, 5, 6, 7, 8, 60, 61, 62, 63, 64, 124, 125,
            10**3, 10**6, 10**9, 10**12, 10**18, 10**30, 10**60, 10**99)


def check(ok, label):
    if not ok:
        raise ValueError(label)


def integer(x, minimum):
    check(type(x) is int and x >= minimum, 'integer lower bound')


def fifth(x):
    integer(x, 0)
    a, b = 0, 1 << ((x.bit_length()+4)//5)
    while b-a > 1:
        m = (a+b)//2
        if m**5 <= x:
            a = m
        else:
            b = m
    return a


def prefix(n, epsilon=Q(2)):
    """Return zero for an empty range starting at rank two."""
    integer(n, 2)
    check(isinstance(epsilon, (Q, int)) and epsilon > 0, 'positive tolerance')
    k = min(old.guaranteed(n), fifth((n-1)*epsilon**2//192)-2)
    return k if k >= 2 else 0


def validate(n, r):
    integer(n, 2)
    integer(r, 2)
    check(r <= MAX_RANK and n >= old.size(r), 'rank outside the cubic guarantee')


def width(r):
    return 15*(r+2)**2


def sign(n, r, a, b):
    """Negative strictly before, positive strictly after, zero undecided."""
    validate(n, r)
    integer(a, 0)
    integer(b, 1)
    p, q = old.quotient(r)
    x = q*((n-1)*a*a+4*a*b)-p*b*b
    y = width(r)*q*a*a
    return -1 if x < -y else 1 if x > y else 0


def bracket(n, r, base=None):
    """Solve two integer quadratics directly, preserving strict endpoints."""
    validate(n, r)
    if base is None:
        base = 10**(len(str(n))+3)
    integer(base, 1)
    p, q = old.quotient(r)

    def edge(s):
        t = n-1+s*width(r)
        check(t > 0, 'positive coefficient')
        h = isqrt((4*q*q+t*p*q)*base*base)
        m = (h-2*q*base)//(t*q)
        v = q*(t*m*m+4*m*base)-p*base*base
        check(v <= 0 < v+q*(t*(2*m+1)+4*base), 'quadratic floor')
        return m-(v == 0) if s == 1 else m+1
    lo, hi = edge(1), edge(-1)
    check(0 <= lo < hi <= base, 'ordered endpoints')
    check(sign(n, r, lo, base) == -1 and sign(n, r, lo+1, base) >= 0 and
          sign(n, r, hi-1, base) <= 0 and sign(n, r, hi, base) == 1, 'endpoints')
    return lo, hi, base


def local_sites(n, r, z):
    """Bounds on the number of nonzero sites, relative to switch r."""
    validate(n, r)
    check(isinstance(z, (Q, int)) and z > 0, 'positive rational')
    a, b = z.numerator, z.denominator
    d = sign(n, r, a, b)
    p, q = old.quotient(r)
    delta = q*(n-1)*a*a-p*b*b
    if abs(2*delta) <= q*b*b:
        if r == 2 and n >= START and ((n-1)*a) % b == 0:
            j = (n-1)*a//b
            d = 1 if 27*(n-1) <= 4*(j+2)**2+65 else -1
        return r+1+(d > 0), r+2-(d < 0)
    if d > 0 and 4*delta <= 3*q*b*b:
        return r+2, r+2
    return (2, r+1) if d < 0 else (r+2, n) if d > 0 else (2, n)


def mesh(n, r):
    """m, separation verdict, first possible and first certain point, last point.

    Points have the form j/(n-1) strictly between the switch and forecast.
    Either range is empty when its first point exceeds its last point.
    """
    validate(n, r)
    N = n-1
    p, q = old.quotient(r)
    m = isqrt(N*p//q)
    a, b = N*p-m*m*q, (m+1)**2*q-N*p
    check(a >= 0 and b > 0, 'integer square root')
    separated = min(a, b) > 45*(r+2)**3*q
    last = m-(a == 0)
    lo, hi, _ = bracket(n, r, N)
    possible, certain = lo+1, hi
    if separated or (r == 2 and n >= START):
        first = m-1
        if r == 2 and n >= START and a <= 65:
            first -= 1
        check(possible <= first <= certain, 'consistent mesh bounds')
        if separated:
            check(first == m-1 and last == m, 'strict square gap')
        possible = certain = first
    return m, separated, possible, certain, last


def grid(n, r):
    m, separated, possible, certain, end = mesh(n, r)
    lo, hi, d = bracket(n, r)
    return (r, lo, hi, d, m, int(separated), possible, certain, end,
            max(0, end-certain+1), max(0, end-possible+1))


def blocks(m):
    """Open left and closed right endpoint of the triple block."""
    integer(m, FIRST)
    return 4*m*m//27+1, (4*m*m+65)//27+1


def count(n):
    """Number of lengths from START through n with three strict points."""
    integer(n, 0)
    if n < START:
        return 0
    m = isqrt(27*(n-1)//4)
    a, b = blocks(m)
    return 62*(m//27-2500)+PREFIX[m%27]+min(n, b)-a


def nth(k):
    """Index starts at one."""
    integer(k, 1)
    cycle, u = divmod(k-1, 62)
    t = bisect_right(PREFIX, u)-1
    return blocks(FIRST+27*cycle+t)[0]+1+u-PREFIX[t]


def discrepancy(n, digits=12):
    """Exact floor of 10^digits times 27*(count+155000)-62*sqrt(27*N/4)."""
    integer(n, START)
    integer(digits, 0)
    check(digits <= 240, 'decimal places')
    scale = 10**digits
    w = 31**2*27*(n-1)*scale**2
    t = isqrt(w)
    d = 27*(count(n)+155000)*scale
    check((d-80*scale)**2 <= w <= (d+26*scale)**2, 'discrepancy interval')
    return d-t-(t*t != w)


def length(n):
    m, _, left, right, end = mesh(n, 2)
    check(left == right, 'exact second gap')
    c = count(n)
    return (n, m, 27*(n-1)-4*m*m, left, end, end-left+1, c,
            nth(c) if c else '', nth(c+1), discrepancy(n))


def ordinal(k):
    n = nth(k)
    a, b = count(n-1), count(n)
    check((a, b) == (k-1, k), 'inverse count')
    return k, n, a, b, isqrt(27*(n-1)//4)


def witness(x, bound):
    """Construct a late length whose discrepancy is close to x."""
    check(isinstance(x, (Q, int)) and -26 <= x <= 80, 'target discrepancy')
    integer(bound, 0)
    residue, top = (9, 36) if x <= 36 else (17, 80)
    m = 27*max(2500, (bound+26)//27)+residue
    p = m+(top-Q(x))/62
    n = max(blocks(m)[1], 4*p*p//27+1)
    check(bound <= n and count(n) == 62*((m+1)//27-2500)+PREFIX[(m+1)%27],
          'flat cell')
    # Both endpoints are positive after transposition. Square to verify.
    a = 27*(count(n)+155000)-x
    check((a-Q(1054,m))**2 <= 31**2*27*(n-1) <= (a+Q(1054,m))**2,
          'recurrence bound')
    return n, m


def probes():
    # This audit derives signs from the actual three-site and four-site scores.
    # The four probes are at or to the left of the nominal transition.
    trial = total = 0
    for n in range(START, START+65536):
        N = n-1
        m = isqrt(27*N//4)
        hits = []
        for j in range(m-3, m+1):
            s = four.sign_at(n, j, N)
            check(s != 0 and (s > 0) == (27*N <= 4*(j+2)**2+65), 'score sign')
            if s > 0 and 4*j*j < 27*N:
                hits.append(j)
            trial += 1
        check(len(hits) in (2,3), 'number of hits')
        total += len(hits) == 3
        check(count(n) == total, 'running count')
    print('Consecutive lengths, direct score differences, triples', 65536, trial, total)

    cases = set()
    for m in range(FIRST, FIRST+27):
        a, b = blocks(m)
        check(b-a == PREFIX[m%27+1]-PREFIX[m%27] in (2,3), 'period')
        for n in range(a, b+2):
            if n >= START:
                cases.add(n)
    for n in sorted(cases.union(LENGTHS)):
        N = n-1
        m, _, i, k, end = mesh(n, 2)
        hits = []
        for j in range(m-3, m+1):
            words = four.independent(n, j, N)
            sizes = {len(word) for word in words}
            check(sizes == {4 if i <= j else 3}, 'independent winner')
            if sizes == {4} and 4*j*j < 27*N:
                hits.append(j)
        check(i == k and list(range(i, end+1)) == hits, 'endpoint checks')
        check(count(n)-count(n-1) == (len(hits) == 3), 'count increment')
        discrepancy(n)
    print('Boundary lengths checked by the height polynomial', len(cases.union(LENGTHS)))

    tally = 0
    for m in range(FIRST, isqrt(27*(10**12-1)//4)+1):
        tally += min(10**12-1, (4*m*m+65)//27)-4*m*m//27
    check(tally == count(10**12) == 5810954, 'direct sum to one trillion')
    check(nth(10**12) == 28095742320404421082979, 'trillionth exception')
    print('Direct sum through 10^12, length at ordinal 10^12', tally, nth(10**12))

    rng = Random(675000001)
    for j in range(4096):
        k = j+1 if j < 512 else rng.randrange(1, 10**rng.randrange(2,100))
        ordinal(k)
        n = rng.randrange(START, MAX_N)
        c = count(n)
        check((not c or nth(c) <= n) and n < nth(c+1), 'random length')
        discrepancy(n)
    for x in range(-260, 801):
        for t in (0, 10**9, 10**60):
            witness(Q(x, 10), t)
    print('Inverse/count pairs, recurrence probes', 4096, 1061*3)

    # Bracket endpoints use two distinct calculations, a quadratic floor and
    # bisection on the sign. The latter steers to either edge of the zero band.
    for r in tuple(range(2, 257))+(309, 310, 512, 1024):
        n = old.size(r)
        lo, hi, b = bracket(n, r)
        for left, mark in ((True, lo), (False, hi)):
            i, j = 0, b
            while j-i > 1:
                k = (i+j)//2
                if sign(n, r, k, b) < (0 if left else 1):
                    i = k
                else:
                    j = k
            check(mark == (i if left else j), 'independent bisection')
        check(local_sites(n, r, Q(lo, b)) == (r+1, r+1) and
              local_sites(n, r, Q(hi, b)) == (r+2, r+2), 'rank localization')
        N = max(n-1, 48*(r+2)**5)
        check(prefix(N+1) == r and prefix(N) < r, 'prefix boundary')
    print('Minimal lengths checked by bisection', 259)

    for r in (2, 3, 8, 16, 50):
        n = DEFAULT
        N = n-1
        p, q = old.quotient(r)
        m = isqrt(N*p//q)
        for j in (m, m+1):
            d = 45*(r+2)**3*q
            u = (j*j*q-d+p-1)//p
            v = (j*j*q+d)//p
            check(v-u+1 <= 60*(r+2)**2, 'short square band')
            for z in (u-1, u, v, v+1):
                check(mesh(z+1, r)[1] == (z < u or z > v), 'band boundary')
    print('Square-band endpoints and neighbors', 40)


def run(write=False):
    probes()
    old.table('grid-lengths.csv',
              'length m remainder first last points count3 previous next discrepancy_floor12',
              [length(n) for n in LENGTHS], write)
    old.table('grid-switches.csv',
              'rank left right denominator m separated first_possible first_certain last '
              'min_points max_points', [grid(DEFAULT, r) for r in RANKS], write)
    old.table('grid-ordinals.csv', 'ordinal length count_before count_through m',
              [ordinal(k) for k in ORDINALS], write)
    check(prefix(DEFAULT) == 113, 'early prefix')
    check(mesh(DEFAULT, 50) == (11716270, True, 11716269, 11716269, 11716270),
          'two-point example')
    check(bracket(DEFAULT, 309) == (290052844039, 290053264854, 10**16) and
          bracket(DEFAULT, 310) == (290521048178, 290521472386, 10**16),
          'Lean brackets')
    z = Q(29, 10**6)
    check(old.count_range(DEFAULT, z) == (310,311) and
          local_sites(DEFAULT, 309, z) == (310,310), 'resolved query')
    print('Length, cubic prefix, early prefix', DEFAULT, old.guaranteed(DEFAULT),
          prefix(DEFAULT))
    print('Mesh at rank 50', *mesh(DEFAULT, 50))
    for r in (309,310):
        print('Strict bracket at rank', r, *bracket(DEFAULT, r))
    print('Support bounds at 29/1000000', *local_sites(DEFAULT, 309, z))
    print('All two-grid-point checks passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--length', type=int)
    parser.add_argument('--weight', type=Q)
    parser.add_argument('--rank', type=int)
    parser.add_argument('--ordinal', type=int)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if all(x is None for x in (args.length, args.weight, args.rank, args.ordinal)):
        run(args.write)
        return
    check(not args.write, 'write takes no query')
    if args.ordinal is not None:
        check(1 <= args.ordinal <= 10**99, 'ordinal range')
        print('Ordinal, length, count before, count through, m', *ordinal(args.ordinal))
    n = args.length if args.length is not None else (
        nth(args.ordinal) if args.ordinal is not None else DEFAULT)
    r = 2 if args.rank is None else args.rank
    check(2 <= n <= MAX_N, 'length range')
    check(2 <= r <= MAX_RANK, 'rank range')
    print('Length, cubic prefix, early prefix (from two)', n, old.guaranteed(n), prefix(n))
    if n >= START:
        print('Rank two. Length, m, remainder, first, last, points, count, '
              'previous, next, discrepancy floor at 10^12', *length(n))
    if n < old.size(r):
        print('Cubic condition requires at least', old.size(r))
        return
    print('Switch rank, strict left and right numerators, denominator', r, *bracket(n, r))
    row = grid(n, r)
    print('m, separated, first possible, first certain, last, minimum and maximum count',
          *row[4:])
    if args.weight is not None:
        print('Support size bounds at', args.weight, *local_sites(n, r, args.weight))


if __name__ == '__main__':
    main()
