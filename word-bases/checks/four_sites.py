"""Exact checks for four-site maximizers of two spotted tilings.

Run without options to verify the stored certificates. --write regenerates
the CSV. Use --second N for an isolated support switch or --value N P Q
for all optimizers at the rational weight P/Q in the proved zone.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse
import csv
import io

from marked import census
from transition_shift import LENGTHS, crossing_cell, square_cell


START = 675_000_001
LEFT, GAMMA, RIGHT = Q(6749, 1000), Q(27, 4), Q(6751, 1000)
LOW = Q(1, 10_000)
TABLE = Path(__file__).resolve().parents[1] / 'evidence' / 'quartet-roots.csv'
LENS = (START, START+1, START+2, 675054001, 675054002, 700000000,
        10**9, 10**9+1, 10**10+1, 10**12, 10**18+1, 10**24,
        7*10**26+1, 10**30, 10**40, 10**60+1, 10**80, 10**120)


def check(p, message):
    if not p:
        raise ValueError(message)


def word(a, b, c):
    """Return sparse (location, digit) pairs, indexed from zero."""
    check(min(a, b, c) > 0, 'nonpositive gap')
    return ((0, a), (a, a+b+1), (a+b, b+c+1), (a+b+c, c))


def triple(i, j):
    check(min(i, j) > 0, 'nonpositive central gap')
    return ((0, i), (i, i+j+2), (i+j, j))


def coefficients(a, b, c):
    """Polynomial for the unnormalized mass of word(a,b,c)."""
    check(min(a, b, c) > 0, 'nonpositive gap')
    return +Counter({4: 2+2*(a == c), 5: 2*(a != c),
                     6: 4*b+2*(min(a,c)-1), 7: 2*b*(a+c-2),
                     8: b*(a-1)*(c-1)})


def transfer(n, sparse):
    """Use only row endpoints, positive jumps and the interval rule."""
    now = {(0, 0, 0): 1}
    for i, w in sparse:
        nxt = defaultdict(int)
        for (x, y, h), count in now.items():
            for p in range(w+1):
                q = w-p
                if p and not (x <= i < x+p <= n):
                    continue
                if q and not (y <= i < y+q <= n):
                    continue
                nxt[x+p, y+q, h+bool(p)+bool(q)] += count
        now = nxt
    return Counter({h: v for (x, y, h), v in now.items() if x == y == n})


@lru_cache(maxsize=None)
def small(n):
    number, table = census(n)
    count = forms = 0
    for v, hist in table.items():
        sites = tuple((i, x) for i, x in enumerate(v) if x)
        if len(sites) == 4:
            check(transfer(n, sites) == hist, ('endpoint check', v))
            count += 1
    for a, j in combinations(range(1, n-1), 2):
        b, c = j-a, n-1-j
        d = dict(word(a, b, c))
        v = tuple(d.get(i, 0) for i in range(n))
        check(table[v] == coefficients(a, b, c), ('word', v))
        forms += 1
    return number**2, len(table), count, forms


def gap_test(a, b, p, q):
    """Numerator of the quadratic jump test, denominator q^2."""
    return -6*q*q + 4*(b-2*a)*p*q + ((2*a-1)*b-2*a*a)*p*p


def scores(n, p, q):
    """Scale all normalized masses by q^6/p^2."""
    check(0 < 10000*p <= q and 6749*q*q <= 1000*(n-1)*p*p <= 6751*q*q,
          'weight outside the proved zone')
    N, i, j = n-1, (n-1)//2, n//2
    a = (n*p-2*q)//(3*p)
    b = N-2*a
    check(a > 0 and b >= 3, 'infeasible candidate')
    def r(k):
        return 2*q+(k-1)*p
    def four(k):
        return (N-2*k)*p*p*r(k)**2 + 2*q*q*(2*q*q+(k-1)*p*p)
    u, v = four(a), four(a+1)
    three = q*q*r(i)*r(j)
    check(v-u == p*p*gap_test(a, b, p, q), 'jump identity')
    return a, three, u, v


def sign_at(n, p, q):
    _, three, u, v = scores(n, p, q)
    return max(u, v)-three


def winners(n, p, q):
    a, three, u, v = scores(n, p, q)
    i, j = (n-1)//2, n//2
    candidates = {triple(i,j): three, triple(j,i): three,
                  word(a,n-1-2*a,a): u, word(a+1,n-3-2*a,a+1): v}
    top = max(three, u, v)
    return {key: val for key, val in candidates.items() if val == top}


def independent(n, p, q):
    """Compare with the centered triple and the height coefficients."""
    z = Q(p, q)
    a, t, u, v = scores(n, p, q)
    N = n-1
    centered = ((N*z*z+4*z-2*z*z)**2-(N%2)*z**4)/4
    check(centered == Q(t*p*p, q**6), 'centered triple')
    M = (N*z*z+4*z-2*z*z)/3
    check(a == (M-2*z+z**2)//(z**2), 'adjusted floor')
    for k, expected in ((a,u),(a+1,v)):
        c = coefficients(k, N-2*k, k)
        raw = sum(count*z**height for height, count in c.items())
        check(raw == Q(expected*p**4, q**8), 'height polynomial')
        r = 2*z+(k-1)*z*z
        target = M**3+z**2*(4+2*M-4*z)
        loss = (M-r)**2*(M+2*r)+2*z**2*(M-r)
        check(raw/z**2 == target-loss, 'exact loss')
        if expected == max(t, u, v):
            check(-z**4/2 <= loss <= 11*z**4, 'sharp bounds')
    return tuple(winners(n,p,q))


def grid_for(n):
    return 10**(3*len(str(n))+36)


@lru_cache(maxsize=None)
def second(n):
    check(START <= n <= 10**200, 'supported lengths are 675000001 through 10^200')
    N, grid = n-1, grid_for(n)
    s, S = square_cell(GAMMA/N, grid)
    l = square_cell(LEFT/N, grid)[1]*grid
    r = s*grid
    check(l.denominator == r.denominator == 1, 'integer ticks')
    a, b = int(l), int(r)
    check(sign_at(n,a,grid) < 0 < sign_at(n,b,grid), 'initial signs')
    while a+1 < b:
        k = (a+b)//2
        if sign_at(n,k,grid) > 0:
            b = k
        else:
            a = k
    v = sign_at(n,a,grid)
    check(v <= 0 < sign_at(n,b,grid), 'directed second bracket')
    z, Z = Q(a,grid), Q(a if v == 0 else b,grid)
    for t in (z,Z):
        independent(n,t.numerator,t.denominator)
    d, D = N*(s-Z), N*(S-z)
    check(2+S < d <= D and Z < s-2/Q(N), 'critical probe')
    # Bound the coefficient of s^2 and the residual after its removal.
    x = d-2-Q(11,9)*S
    X = D-2-Q(11,9)*s
    check(x <= X < 0, 'second sign')
    c, C = x/(s*s), X/(S*S)
    err = (x+Q(1520,729)*s*s, X+Q(1520,729)*S*S)
    check(max(map(abs, err)) < 20*s**3, 'second remainder')
    check(0 <= C-c < Q(1,10**30), 'second coefficient width')
    return dict(n=n, grid=grid, nominal=(s, S), exact=(z, Z), travel=(d, D),
                coefficient=(c, C), residual=err)

def decimal(bounds, places=18):
    """Outward rounding, valid for both signs."""
    a,b = bounds
    check(a <= b and 1 <= places <= 1200, 'ordered decimal interval')
    t = 10**places
    def fmt(x):
        sign = '-' if x < 0 else ''
        k, r = divmod(abs(x),t)
        return f'{sign}{k}.{r:0{places}d}'
    return fmt(a*t//1), fmt(-(-b*t//1))


def first_check(n):
    N, g = n-1, grid_for(n)
    l,r = square_cell(3,g)
    s = square_cell((2+2*l)/N,g)[0]
    S = square_cell((2+2*r)/N,g)[1]
    z,Z = crossing_cell(n,g)
    d = (6+2*l)/3-N*(S-z)
    D = (6+2*r)/3-N*(s-Z)
    lo,hi = (12+4*l)/9, (12+4*r)/9
    b,B = -(6+16*r)/27, -(6+16*l)/27
    x, X = d-hi*S, D-lo*s
    check(x <= X < 0, 'first sign')
    c,C = x/s**2, X/S**2
    check(0 <= C-c < Q(1,10**30), 'first coefficient width')
    check(max(abs(x-B*s**2),abs(X-b*S**2)) < 20*s**3, 'first remainder')
    return c,C


def shape_bracket():
    """Two winners of the same support inside the zone, by continuity."""
    n, g = 675054001, 10**45
    a = 224_993_333+18_000
    b = n-1-2*a
    def at(p):
        k, t, u, v = scores(n,p,g)
        check(k == a and max(u,v) > t, 'four beyond the switch')
        return gap_test(a,b,p,g)
    # Reciprocal weights 10000.5 through 10000.4 in decreasing order.
    l, r = 2*g//20001+1, 5*g//50002
    check(0 < b < 2*a and (2*a-1)*b > 2*a*a, 'one positive root')
    check(at(l)<0<at(r), 'shape change')
    while l+1 < r:
        k = (l+r)//2
        if at(k) <= 0:
            l = k
        else:
            r = k
    check(at(l) <= 0 < at(r), 'quadratic enclosure')
    return n, a, Q(l,g), Q(l if at(l) == 0 else r,g)


def table():
    s = io.StringIO()
    w = csv.writer(s, lineterminator='\n')
    w.writerow(('n','grid_power','left_tick','right_tick','left_gap','right_gap',
                'delta_low','delta_high','coefficient_low','coefficient_high'))
    for n in LENS:
        data = second(n)
        q = data['grid']
        lo,hi = (int(t*q) for t in data['exact'])
        def best_gap(k):
            a, _, u, v = scores(n,k,q)
            return a+(v>u)
        w.writerow((n,len(str(q))-1,lo,hi,best_gap(lo),best_gap(hi),
                    *decimal(data['travel']),*decimal(data['coefficient'])))
    return s.getvalue()


def run(write=False):
    check(__debug__, 'enable Python assertions')
    total = [sum(v) for v in zip(*(small(n) for n in range(4,9)))]
    print('Full enumeration, lengths 4 through 8')
    print('Ordered pairs, vectors, four-site vectors, special words', *total)
    words = 0
    for N in range(3,21):
        for a,j in combinations(range(1,N),2):
            b,c = j-a,N-j
            check(transfer(N+1,word(a,b,c))==coefficients(a,b,c), 'transfer formula')
            words += 1
    print('All positive gap triples through length 21', words)
    tests = 0
    for n in LENS:
        grid = 10**(len(str(n))+16)
        l = square_cell(LEFT/(n-1),grid)[1]
        r = min(LOW, square_cell(RIGHT/(n-1),grid)[0])
        for k in range(41):
            z = (l*(40-k)+r*k)/40
            independent(n,z.numerator,z.denominator)
            tests += 1
    print('Rational zone probes', tests)
    for n in LENGTHS:
        first_check(n)
    print('First-switch series', len(LENGTHS))
    print('First quadratic coefficient at 10^40', *decimal(first_check(10**40)))
    expected = table().encode('ascii')
    if write:
        TABLE.write_bytes(expected)
    check(TABLE.read_bytes()==expected,'stored crossing table')
    print('Second-switch certificates',len(LENS))
    print('Switch at 675000001',*decimal(second(START)['exact'],30))
    print('Second quadratic coefficient at 10^120',*decimal(second(10**120)['coefficient']))
    ex = independent(START,1,10000)
    check(ex == (word(224993334,225013332,224993334),),'large example')
    print('Unique winner at 1/10000',ex[0])
    n,a,l,r = shape_bracket()
    check(independent(n,5,50002) == (word(a+1,n-3-2*a,a+1),),'rounding exception')
    print('Shape crossing',n,a,a+1,*decimal((l,r),28))
    print('All four-site checks passed')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--write', action='store_true')
    g.add_argument('--second', type=int, metavar='N')
    g.add_argument('--value', type=int, nargs=3, metavar=('N','P','Q'))
    args = ap.parse_args()
    try:
        if args.value is not None:
            n,p,q = args.value
            print('Winners as zero-based (site, digit) pairs')
            for v in independent(n,p,q):
                print(v)
        elif args.second is not None:
            d = second(args.second)
            print('Length',args.second)
            for label in ('exact','nominal','travel','coefficient'):
                print(label,*decimal(d[label], max(30,len(str(args.second))+15)))
            print('Exact endpoints',*d['exact'])
        else:
            run(args.write)
    except ValueError as exc:
        ap.error(str(exc))


if __name__=='__main__':
    main()
