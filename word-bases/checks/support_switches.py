"""Exact small phase diagrams and large support-count brackets.

All comparisons are integer or rational. No external packages. The small
diagrams cover every positive real weight. For large n the certificate applies
the sufficient margin and monotonicity tests in the support-switches paper.
"""
import argparse
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
from functools import lru_cache
import io
from pathlib import Path

from marked import census


OUT = Path(__file__).resolve().parents[1] / 'evidence'
GRID = 10**12
SAMPLE = (10, 66, 70, 100)
RADIUS = Q(1, 10000)


def check(condition, description):
    if not condition:
        raise ValueError(description)


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q, strict=True))


def score(p, a, b):
    """b^degree times the polynomial at a/b. Coefficients start at z^2/z^2."""
    value, power = 0, 1
    for c in reversed(p):
        value, power = value*a + power*c, power*b
    return value


def linear(p, a, b):
    """Multiply p by a + b u."""
    return [a*x + b*y for x, y in zip([*p, 0], [0, *p])]


@lru_cache(maxsize=128)
def denominators(degree, grid, infinite):
    out = [[1]]
    for _ in range(degree):
        out.append(linear(out[-1], grid, 0 if infinite else grid))
    return out


def transform(p, a, b, grid=GRID):
    """Homogenize p on [a/grid,b/grid] or on [a/grid,infinity).

    For a finite right endpoint put z=(a+b u)/(grid+grid u).
    For b=None put z=(a+grid u)/grid. Clear the positive denominator.
    """
    check(grid > 0 and a >= 0 and (b is None or b > a), 'interval')
    powers = denominators(len(p)-1, grid, b is None)
    result = [p[-1]]
    for k, c in enumerate(reversed(p[:-1]), 1):
        result = linear(result, a, grid if b is None else b)
        if c:
            result = [x+c*y for x, y in zip(result, powers[k], strict=True)]
    return result


def positive(p, a, b, grid=GRID):
    """Sufficient for strict positivity including every finite positive endpoint."""
    if min(p) >= 0 and max(p) > 0:
        return True
    c = transform(p, a, b, grid)
    return min(c) >= 0 and max(c) > 0 and (not a or c[0] > 0) and (b is None or c[-1] > 0)


def isolate(left, right, grid=GRID):
    """One sign change gives one crossing on the positive axis."""
    p = sub(right, left)
    signs = [int(v > 0) for v in p if v]
    check(set(signs) == {0, 1} and signs == sorted(signs), 'one change, minus to plus')
    a, b = 0, grid
    check(score(p, 1, grid) < 0 < score(p, b, grid), 'bracket inside (0,1)')
    while b-a > 1:
        m = (a+b)//2
        if score(p, m, grid) < 0:
            a = m
        else:
            b = m
    check(score(p, a, grid) < 0 < score(p, b, grid), 'strict crossing bracket')
    return a, b


def small(n):
    """Compress the exhaustive census only after checking every vector."""
    check(2 <= n <= 8, 'length must be in 2..8')
    count, words = census(n)
    fibers = defaultdict(list)
    for v, scores in words.items():
        k = sum(x > 0 for x in v)
        check(sum(v) == 2*n and 2 <= min(scores) <= max(scores) <= 2*k, 'degree')
        p = tuple(scores.get(h, 0) for h in range(2, 2*n+1))
        fibers[p].append(v)
    check(sum(sum(p)*len(v) for p, v in fibers.items()) == count**2, 'lost pair')
    return count**2, fibers


def diagram(fibers):
    # The four samples only propose a chain. Verify the entire positive axis.
    chain = list(dict.fromkeys(max(fibers, key=lambda p: score(p, a, 100)) for a in SAMPLE))
    cuts = [isolate(p, q) for p, q in zip(chain, chain[1:])]
    slabs = []
    a = 0
    for i, (l, r) in enumerate(cuts):
        check(a < l < r, 'separated switches')
        slabs.extend(((a, l, chain[i:i+1]), (l, r, chain[i:i+2])))
        a = r
    slabs.extend(((a, GRID, chain[-1:]), (GRID, None, chain[-1:])))
    proofs = 0
    for a, b, active in slabs:
        for p in fibers:
            if p in active:
                continue
            check(any(positive(sub(q, p), a, b) for q in active),
                  ('uncertified competitor', a, b, p))
            proofs += 1
    return chain, cuts, proofs


def rows(n, fibers, chain, cuts):
    for i, p in enumerate(chain):
        kinds = {sum(x > 0 for x in v) for v in fibers[p]}
        check(len(kinds) == 1, 'support count')
        winners = '|'.join(' '.join(map(str, v)) for v in sorted(fibers[p]))
        l, u = cuts[i] if i < len(cuts) else ('', '')
        yield (n, i+1, kinds.pop(), winners, ' '.join(map(str, p)), l, u)


def table(items):
    s = io.StringIO(newline='')
    out = csv.writer(s, lineterminator='\n')
    out.writerow(('n', 'phase', 'support', 'vectors', 'coefficients_from_h2',
                  'next_lower_in_trillionths', 'next_upper_in_trillionths'))
    out.writerows(items)
    return s.getvalue().encode('ascii')


def finite():
    totals = Counter()
    items = []
    for n in range(2, 9):
        pairs, fibers = small(n)
        chain, cuts, proofs = diagram(fibers)
        ready = list(rows(n, fibers, chain, cuts))
        items.extend(ready)
        totals.update(pairs=pairs, vectors=sum(map(len, fibers.values())),
                      polynomials=len(fibers), comparisons=proofs, cuts=len(cuts))
        print('n =', n, 'supports', [x[2] for x in ready], 'switch cells', [a for a, _ in cuts])
    for name, num in sorted(totals.items()):
        print(name, '=', num)
    return table(items)


def branch(x, r):
    check(r >= 1 and x >= 0, 'branch parameters')
    return 2+x if r == 1 else (Q(x)/r)**r


def junction(r):
    check(r >= 2, 'first junction is irrational')
    return Q((r+1)**(r+1), r**r)


def leaders(x):
    """All active branches. Branches with k >= x, k >= 2 are at most one."""
    x = Q(x)
    check(x >= 0, 'negative scaled length')
    scores = {i: branch(x, i) for i in range(1, max(2, int(x)+1))}
    best = max(scores.values())
    return tuple(i for i, v in scores.items() if v == best)


def constants(B):
    check(B > 0, 'positive integer bound')
    e = 4**B
    return e, 2*(e*e+e+6)


def margin(x, r, B):
    """The unused tail is at most one, as x < B."""
    check(0 < x < B and 1 <= r < B, 'wrong cap or index')
    return branch(x, r)-max([Q(1)]+[branch(x, k) for k in range(1, B) if k != r])


def endpoints(r, radius):
    check(radius > 0, 'positive radius')
    x = junction(r)
    a, b = x-radius, x+radius
    B = int(b)+1
    gap = min(margin(a, r, B), margin(b, r+1, B))
    check(gap > 0, 'interval reaches another branch')
    return a, b, B, gap


def validate(r, radius, n):
    """Apply the margin tests at sqrt(x/(n-1)) without taking square roots."""
    check(n >= 2, 'positive denominator')
    a, b, B, g = endpoints(r, radius)
    e, d = constants(B)
    t = b/(n-1)
    check(n*t <= B and (4*e)**2*t <= 1, 'regime failed')
    check((e*d)**2*t < 1 and d*d*t < g*g, 'tiny or margin test failed')
    return a, b


def sufficient(r, radius=RADIUS):
    """Return the first integer n passing these four sufficient tests."""
    a, b, B, g = endpoints(r, radius)
    e, d = constants(B)
    # Use strict > in the two margin tests and weak >= in the regime test.
    strict = max(b*(e*d)**2, b*d*d/(g*g))
    weak = max(b/(B-b), b*(4*e)**2)
    n = 1 + max(int(strict)+1, -(-weak//1))
    check(validate(r, radius, n) == (a, b), 'inconsistent certificate')
    return n


def pattern(n, r):
    check(r >= 2 and n-1 >= r*r, 'room for gaps')
    k = (n-1)//r+1
    d = n-1-(r-1)*k
    digits = (d, d+k+1) + (2*k,)*(r-2) + (k+1,)
    positions = (0,) + tuple(d+j*k for j in range(r))
    check(d > 0 and k <= d+r and positions[-1] == n-1, 'integer rounding')
    check(sum(digits) == 2*n and len(digits) == r+1, 'weight balance')
    return k, d, positions, digits


def witness(n, r, z):
    z = Q(z)
    x = (n-1)*z*z
    check(x >= r and 0 < z <= Q(1, r+1), 'witness outside bounds')
    k, d, _, _ = pattern(n, r)
    mass = (2*z+(d-1)*z*z)*(k*z*z)**(r-1)
    check(mass >= branch(x, r)+z, 'lost first-order gain')
    return mass


def large():
    N = 1_429_155
    credited = 0
    for r in range(2, 33):
        x = junction(r)
        check(leaders(x) == (r, r+1), 'adjacency')
        check(x < junction(r+1), 'increasing')
        for radius in (RADIUS, Q(1, 10**12)):
            a, b, _, _ = endpoints(r, radius)
            check(leaders(a) == (r,) and leaders(b) == (r+1,), 'left or right phase')
            n = sufficient(r, radius)
            check(validate(r, radius, n) == (a, b), 'computed length')
            if radius == RADIUS:
                N = max(N, n)
                if r <= 5:
                    print('rank', r, 'junction', x, 'sufficient length', n)
        for residue in range(r):
            m = 4**(int(x)+2)
            n = int(x*m*m)//r*r+1+residue
            witness(n, r, Q(1, m))
            credited += 1
    for r in range(2, 33):
        validate(r, RADIUS, N)
    validate(2, RADIUS, 7*10**26+1)
    print('Ranks 2 through 32, 62 brackets,', credited, 'rounded witnesses')
    print('Common sufficient length for the first 32 switches at radius 1/10000',
          '(first switch by the endpoint theorem)', N)
    checks = 0
    for d in range(81):
        for j in range(41):
            t = Q(j, 40)
            check(2-t <= t**d+(1-t)*2**d, 'degree comparison')
            checks += 1
    print('Exact monomial checks =', checks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true', help='regenerate the finite CSV')
    mode.add_argument('--finite', nargs=2, metavar=('N', 'Z'), help='exact winners for 2..8')
    mode.add_argument('--limit', type=Q, metavar='X', help='support counts in the limiting envelope')
    mode.add_argument('--rank', type=int, metavar='R', help='finite bracket for ranks 2..128')
    parser.add_argument('--radius', type=Q, default=RADIUS, help='positive rational radius for --rank')
    args = parser.parse_args()
    if args.finite:
        n, z = int(args.finite[0]), Q(args.finite[1])
        check(z > 0, 'positive weight')
        _, fibers = small(n)
        values = {p: score(p, z.numerator, z.denominator) for p in fibers}
        top = max(values.values())
        print('Maximum mass', Q(top*z.numerator**2, z.denominator**(2*n)))
        print('Winners', sorted(v for p in values if values[p] == top for v in fibers[p]))
    elif args.limit is not None:
        check(0 <= args.limit <= 512, 'choose X in [0,512]')
        print('Limiting support counts', [r+1 for r in leaders(args.limit)])
    elif args.rank is not None:
        r, radius = args.rank, args.radius
        check(2 <= r <= 128, 'rank must lie in 2..128')
        n = sufficient(r, radius)
        l, u = validate(r, radius, n)
        print('For every n >=', n, 'the switch from', r+1, 'to', r+2,
              'has', l, '< (n-1) z^2 <', u)
    else:
        data = finite()
        large()
        path = OUT / 'support-switches.csv'
        if args.write:
            path.write_bytes(data)
        check(data == path.read_bytes().replace(b'\r\n', b'\n'), 'stored finite diagram differs')
        print('Finite diagram verified for all z > 0 and n = 2 through 8')


if __name__ == '__main__':
    main()
