"""Finite checks of the two thresholds using only integer arithmetic.

At length three compare whole polynomials on (0,1). Independently check
the all-twos envelope from 17/20 through length seven except for (3,0,3).
Use --weight a/b for exact counts and maximizers at a positive rational weight.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb, isqrt

from marked import census, polynomial, scaled

RIVAL = (3, 0, 3)
SCALE = 10**6


def require(ok, label):
    if not ok:
        raise ValueError(label)


def classify(a, b):
    """Classify z=a/b by P(z) and the test B^3 >= 2 for B^2=t(B+2)."""
    require(type(a) is type(b) is int and a > 0 and b > 0, 'positive fraction')
    x, y = a*a, b*b
    if x*x + 2*x*y >= 2*y*y:
        return 'exact', SCALE

    # B^3 = (t^2+2t) B + 2t^2. Test B >= u/v by the signs
    # of u and of the defining quadratic at u/v.
    u, v = 2*(y*y-x*x), x*x+2*x*y
    if u > 0 and y*u*u > x*v*(u+2*v):
        return 'growing', None

    # Round B/t up to six places, directly by an integer square root.
    d = x*SCALE
    m = (d + isqrt(d*d + 8*x*y*SCALE*SCALE)) // (2*x)
    if x*m*(m-SCALE) < 2*y*SCALE*SCALE:
        m += 1
    require(x*(m-1)*(m-1-SCALE) < 2*y*SCALE*SCALE <= x*m*(m-SCALE),
            'upward rounding')
    return 'bounded', m


def gap(a, b):
    """Coefficients of a-b from the constant term up."""
    return tuple(a.get(j, 0)-b.get(j, 0) for j in range(1+max((*a, *b), default=0)))


def positive(c, low):
    """Strict signs after z=X/(1+X) or z=(17+X)/20, over X>0 or X>=0."""
    d = len(c)-1
    if low:
        # (1+X)^d p(X/(1+X))
        a = [sum(c[j]*comb(d-j, k-j) for j in range(k+1)) for k in range(d+1)]
        return min(a) >= 0 and max(a) > 0
    a = [sum(c[j]*comb(j, k)*17**(j-k)*20**(d-j) for j in range(k, d+1))
         for k in range(d+1)]
    return a[0] > 0 and min(a) >= 0


def coefficients(n):
    # Recurrence in the monomial basis, independent of the census.
    u, v = Counter({0: 1}), Counter({2: 1})
    for _ in range(n):
        u, v = v, Counter({j+2: v[j]+2*u[j] for j in v.keys() | u.keys()})
    return u


def check_fibers(n, table):
    twos = (2,)*n
    ref = coefficients(n)
    require(table.get(twos) == ref, ('all twos', n))
    if n == 3:
        require(table.get(RIVAL) == {2: 2, 4: 2}, '303 coefficients')
        require(gap(ref, table[RIVAL]) == (0, 0, -2, 0, 2, 0, 1), 'threshold factor')
    checked = 0
    for v, hist in table.items():
        require(len(v) == n and sum(v) == 2*n and hist and
                all(2 <= h <= 2*n and c > 0 for h, c in hist.items()), ('support', v))
        if v in (twos, RIVAL):
            continue
        require(positive(gap(ref, hist), False), ('all-twos comparison', v))
        if n == 3:
            require(positive(gap(table[RIVAL], hist), True), ('competitor comparison', v))
        checked += 1
    return checked


def maximum(table, n, a, b):
    best, names = -1, []
    for v, hist in table.items():
        w = scaled(hist, n, a, b)
        if w > best:
            best, names = w, [v]
        elif w == best:
            names.append(v)
    return best, sorted(names)


def example(weight):
    require(weight > 0, 'positive weight')
    a, b = weight.numerator, weight.denominator
    name, m = classify(a, b)
    print('Weight', weight, 'regime', name)
    if m is not None:
        print('All-length ratio at most', Fraction(m, SCALE))
    for n in range(1, 7):
        _, table = census(n)
        best, names = maximum(table, n, a, b)
        ref = polynomial(n, a, b)
        require(best >= ref > 0 and (m is None or best*SCALE <= m*ref), ('ratio', n))
        if n == 3:
            require(names == ([(2,)*3] if name == 'exact' else [RIVAL]), 'winner')
        print('n', n, 'peak', Fraction(best, b**(2*n)), 'ratio', Fraction(best, ref),
              'winners', names)


def verify():
    p, q = 855599677167352, 10**15
    sign = lambda x: x**4 + 2*x*x*q*q - 2*q**4
    require(sign(p) < 0 < sign(p+1), 'root bracket')
    print('OK  Critical weight strictly between', p, 'and', p+1, 'in units of 10^-15.')
    checked, all_rows, short, groups = 0, 0, 0, []
    for n in range(1, 8):
        size, table = census(n)
        require(sum(sum(hist.values()) for hist in table.values()) == size**2, 'pair count')
        count = check_fibers(n, table)
        if n == 3:
            short = count
        if n <= 6:
            groups.append([dict(g) for g in {tuple(sorted(h.items())) for h in table.values()}])
        checked += count
        all_rows += len(table)
    require((all_rows, checked, short) == (26569, 26561, 24), 'scope')
    print('OK ', checked, 'strict all-twos comparisons from 17/20, lengths 1-7.')
    print('OK ', short, 'strict comparisons with (3,0,3) on (0,1) and the exact remaining factor.')
    bands = Counter()
    for a in range(100, 2001):
        name, m = classify(a, 1000)
        bands[name] += 1
        for n, profiles in enumerate(groups, 1):
            ref = polynomial(n, a, 1000)
            best = max(scaled(hist, n, a, 1000) for hist in profiles)
            require(ref > 0 and ref <= best and (m is None or best*SCALE <= m*ref),
                    ('ratio', a, n))
            if n == 3:
                require((best == ref) == (name == 'exact'), ('finite threshold', a))
    require(bands == {'growing': 598, 'bounded': 158, 'exact': 1145}, 'weight classes')
    print('OK  11406 ratios at 1901 slider weights. Regimes', *bands.values())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weight', type=Fraction)
    args = parser.parse_args()
    if args.weight is None:
        verify()
    else:
        example(args.weight)
