"""Exact arithmetic for the two-site cutoff in sums of spotted tilings.

Run the script without options for the small census, parameter sweep and
comparison with the checked-in CSV. The CLI also accepts a rational weight
and a length, without generating a large vector. No floating point is used.
"""
import argparse
import csv
import io
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path

from marked import census


TABLE = Path(__file__).resolve().parents[1] / 'evidence' / 'sparse-ends.csv'
FIELDS = ('weight', 'last', 'gap_before', 'gap_last', 'gap_next', 'lower_next',
          'higher_next', 'tie')
LIMIT = Fraction(1, 512)
LARGE = 1_429_155


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def rational(z):
    z = Fraction(z)
    check(0 < z <= LIMIT, 'weight must lie in (0, 1/512]')
    return z.numerator, z.denominator


def gap(a, b, n):
    """Multiply the three-site minus two-site mass by b^6/a^2."""
    check(n >= 3, 'at least three sites')
    i, j = (n-1)//2, n//2
    left = a*a*(2*b+(i-1)*a)*(2*b+(j-1)*a)
    right = b*b*(2*b*b+(n-1)*a*a)
    return left-right


def product(a, b, n):
    """Use the shifted product from the independent cutoff test."""
    i, j = (n-1)//2, n//2
    t, c = a*a, (b-a)**2
    return (i*t-c)*(j*t-c)-b*b*(b*b+2*c)


def cutoff(z):
    a, b = rational(z)
    c = (b-a)**2
    k = (c+isqrt(b*b*(b*b+2*c)))//(a*a)
    return 2*k+1+int(product(a, b, 2*k+2) <= 0)


def binary_cutoff(z):
    a, b = rational(z)
    lo, hi = 3, 6*b*b//(a*a)+3
    check(gap(a, b, lo) < 0 < gap(a, b, hi), 'length bracket')
    while hi-lo > 1:
        mid = (lo+hi)//2
        if gap(a, b, mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo


def names(z, n):
    """Compact winners where proved. Outside the window report only the loss."""
    a, b = rational(z)
    check(n >= 3, 'at least three sites')
    if 2*(n-1)*a*a > 11*b*b:
        return ('ends excluded',)
    g = gap(a, b, n)
    i, j = (n-1)//2, n//2
    out = ['ends'] if g <= 0 else []
    if g >= 0:
        out.append(f'C({i},{j})')
        if i != j:
            out.append(f'C({j},{i})')
    return tuple(out)


def row(z):
    a, b = rational(z)
    n = cutoff(z)
    check(n == binary_cutoff(z), ('cutoff', z))
    check(2*n*a*a <= 11*b*b, ('successor outside window', z))
    g = [gap(a, b, k) for k in range(n-1, n+2)]
    check(g == [product(a, b, k) for k in range(n-1, n+2)], 'shifted identity')
    check(g[0] < 0 and g[1] <= 0 < g[2], 'neighboring signs')
    check(g[1] or a == 1, 'rational necessity')
    return (str(Fraction(a, b)), n, *g, n//2, (n+1)//2, int(g[1] == 0))


def pell_pairs(k):
    m, u = 1231, 2131
    for _ in range(k):
        check(u*u+4*m == 3*m*m+2, 'Pell equation')
        yield m, u
        m, u = 7*m+4*u-4, 12*m+7*u-8


def scan(limit):
    odd, even = [], []
    for m in range(512, limit+1):
        v = 3*m*m-4*m+2
        r = isqrt(v)
        if r*r == v:
            odd.append((m, r))
        if m % 2 == 0:
            # A(A+1) = m^2 v is equivalent to (2A+1)^2 = 4 m^2 v + 1.
            w = 4*m*m*v+1
            if isqrt(w)**2 == w:
                even.append(m)
    return odd, even


def bracket(n, places=18):
    """Exact signed gap around the fixed-length threshold, on a decimal grid."""
    check(n >= LARGE and places >= 1, 'large length and positive precision')
    b = 10**places
    lo, hi = 0, b//512+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if gap(mid, b, n) <= 0:
            lo = mid
        else:
            hi = mid
    check(gap(lo, b, n) <= 0 < gap(hi, b, n), 'weight bracket')
    return lo, hi, b


def table():
    stream = io.StringIO()
    out = csv.writer(stream, lineterminator='\n')
    out.writerow(FIELDS)
    fractions = ['1/512', '1/1000', '1/1024', '3/4096', '1/10000', '7/100000',
                 '37/999999', '1/1000000000', '17/1000000000000000000003',
                 '1/1000000000000000000000000000000']
    for z in fractions + [f'1/{m}' for m, _ in pell_pairs(10)]:
        out.writerow(row(z))
    return stream.getvalue().encode('ascii')

def ends(n):
    return (n,) + (0,)*(n-2) + (n,)


def central(i, j):
    return (i,) + (0,)*(i-1) + (i+2+j,) + (0,)*(j-1) + (j,)


@lru_cache(maxsize=16384)
def gap_positive(c, a, b):
    """Test coefficient signs after z=aX/(b(1+X)), including z=a/b."""
    d = len(c)-1
    coeff = [sum(c[h]*a**h*b**(d-h)*comb(d-h, k-h) for h in range(k+1))
             for k in range(d+1)]
    return min(coeff) >= 0 and coeff[-1] > 0


def light_edge(n):
    """Round the positive solution of ((n-1)z^2)^2+8z^2=4 upward."""
    b = 1000
    def f(x):
        return (n-1)**2*x**4 + 8*x*x*b*b - 4*b**4
    a = next(i for i in range(1, b+1) if f(i) >= 0)
    check(f(a-1) < 0 <= f(a), 'light edge')
    return a, b


def small():
    totals = Counter()
    for n in range(2, 9):
        strips, counts = census(n)
        e, p = ends(n), Counter({2: 2, 4: n-1})
        check(counts[e] == p, ('ends', n))
        totals['pairs'] += strips**2
        totals['vectors'] += len(counts)
        a, b = light_edge(n)
        for i in range(n-1):
            for j in range(i+1, n):
                v = tuple(n if k in (i, j) else 0 for k in range(n))
                expected = Counter({2: 2, 4: max(0, n-1-2*max(i, n-1-j))})
                check(counts[v] == expected, ('positions', n, i, j))
                totals['two placements'] += 1
        for i in range(1, n-1):
            j = n-1-i
            expected = Counter({4: 4, 5: 2*(n-3), 6: (i-1)*(j-1)})
            check(counts[central(i, j)] == expected, ('three sites', n, i, j))
            totals['three splits'] += 1
        for v, hist in counts.items():
            if v == e:
                continue
            c = [p[h]-hist[h] for h in range(max(4, max(hist))+1)]
            check(gap_positive(tuple(c), a, b), ('light gap', v, c))
            totals['strict gaps'] += 1
            if sum(x > 0 for x in v) <= 2:
                check(len(c) == 5 and c[2] >= 0 and c[4] >= 0, 'quadratic shape')
                if c[3] < 0:
                    check(4*c[2]*c[4] > c[3]*c[3], 'discriminant')
                else:
                    check(sum(c) > 0, 'zero polynomial')
                totals['sparse rivals'] += 1
    return dict(totals)


def audit():
    c = small()
    print('Direct ordered-pair census for lengths 2 to 8')
    for label, count in sorted(c.items()):
        print(f'{label} = {count}')
    for a in (1, 2, 3, 7, 31, 127, 1009):
        for r in range(1, 258):
            row(Fraction(a, 512*a+r*r))
    print('Two independent cutoff calculations agree for', 7*257, 'rational inputs')
    for m, u in pell_pairs(64):
        d = (m-1)**2+m*u
        check(cutoff(Fraction(1,m)) == 2*d+1 and gap(1, m, 2*d+1) == 0, 'tie length')
    odd, even = scan(1_000_000)
    check(odd == list(pell_pairs(3)) and not even, ('denominator scan', odd, even))
    print('64 exact recursive ties. Denominators from 512 to 1000000')
    print('Odd lengths', [m for m, _ in odd])
    print('Even lengths', even, '(finite scan only)')
    check(cutoff('1/512') == 1429154 and cutoff('1/1000') == 5457795, 'thresholds')
    check(names('1/1000', 5457796) == ('C(2728897,2728898)', 'C(2728898,2728897)'), 'mirrors')
    check(names('1/1231', 8272323) == ('ends', 'C(4136161,4136161)'), 'tie')
    for n in (LARGE, LARGE+1, 5457795, 5457796, 8272323, 10**18):
        l, r, b = bracket(n)
        print(f'Length {n} crossing in [{l}/{b}, {r}/{b})')
    check(table() == TABLE.read_bytes(), 'CSV bytes')
    print('20 stored cutoff rows verified')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weight', type=Fraction)
    parser.add_argument('--length', type=int)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write:
        TABLE.write_bytes(table())
    if args.weight is not None:
        data = row(args.weight)
        print(dict(zip(FIELDS, data)))
        if args.length is not None:
            print('At length', args.length, names(args.weight, args.length))
    elif args.length is not None:
        l, r, b = bracket(args.length)
        print(f'Crossing in [{l}/{b}, {r}/{b})')
    else:
        audit()


if __name__ == '__main__':
    main()
