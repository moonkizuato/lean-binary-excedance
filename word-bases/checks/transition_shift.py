"""Exact checks for the finite translation of support switches.

No floating point and no third party packages. Run without flags to check
the evidence, --first N to enclose the first crossing, or --rank R --places D
for a sufficient length at a later switch. A sufficient bound is not a minimum.
"""
import argparse
import csv
from fractions import Fraction as Q
from functools import lru_cache
import io
from itertools import combinations
from math import isqrt, prod
from pathlib import Path

from marked import census
import support_switches as previous


OUT = Path(__file__).resolve().parents[1] / 'evidence'
FIRST = 1_429_155
LENGTHS = (FIRST, FIRST+1, 1_441_793, 5_457_795, 8_272_323, 10**7,
           10**8+1, 10**10, 10**12+1, 10**18, 10**24+1, 10**40)
DELTA = Q(1, 10000)
PLACES = (6, 60, 180, 720)
check = previous.check


def square_cell(x, grid):
    """Tight grid enclosure, including when the answer falls on the grid."""
    check(grid > 0 and x >= 0, 'positive grid and nonnegative radicand')
    p = Q(x)*grid**2
    a = isqrt(p.numerator//p.denominator)
    return Q(a, grid), Q(a+(a*a != p), grid)


def comparison(n, a, b):
    """The sign of splitValue - side at z=a/b after multiplication by b^4."""
    i, j = (n-1)//2, n//2
    return (2*a*b+(i-1)*a*a)*(2*a*b+(j-1)*a*a)-(2*b*b+(n-1)*a*a)*b*b


def crossing_cell(n, grid):
    check(n >= FIRST and grid >= 512 and grid % 512 == 0, 'invalid first bracket')
    a, b = 0, grid//512
    check(comparison(n, b, grid) > 0, 'upper endpoint')
    while a+1 < b:
        k = (a+b)//2
        if comparison(n, k, grid) > 0:
            b = k
        else:
            a = k
    v = comparison(n, a, grid)
    check(v <= 0 < comparison(n, b, grid), 'sign certificate')
    return Q(a, grid), Q(a if v == 0 else b, grid)


def first(n):
    check(FIRST <= n <= 10**200, 'supported lengths are 1429155 through 10^200')
    N, grid = n-1, 10**(2*len(str(n))+36)
    l, u = square_cell(3, grid)
    g, G = 2+2*l, 2+2*u
    a, A = (4+g)/3, (4+G)/3
    s, S = square_cell(g/N, grid)[0], square_cell(G/N, grid)[1]
    z, Z = crossing_cell(n, grid)
    t, T = N*(s-Z), N*(S-z)
    c, C = (a-T)/S, (A-t)/s
    check(0 < s-A/N <= S-a/N < z <= Z < s, 'corrected, exact, nominal')
    check(2*Z**2 < N*z*z+2*a*z-G and N*Z*Z+2*A*Z-g < 4*z*z, 'scaled error')
    check(0 < t <= T and 1 < c <= C < 4 and C-c < Q(1, 10**30), 'sharp remainder')
    return dict(n=n, grid=grid, nominal=(s, S), translated=(s-A/N, S-a/N),
                exact=(z, Z), travel=(t, T), coefficient=(c, C))


def decimal_cell(bounds, places=16):
    """Decimals rounded outwards at both ends."""
    scale = 10**places
    a, b = bounds
    check(0 <= a <= b and places > 0, 'nonnegative ordered interval')
    def fmt(k):
        return f'{k//scale}.{k%scale:0{places}d}'
    return fmt(int(a*scale)), fmt(-(-b*scale//1))


def first_table():
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator='\n')
    writer.writerow(['n','grid_power','z_left_num','z_right_num',
                     'travel_lo','travel_hi','coefficient_lo','coefficient_hi'])
    for n in LENGTHS:
        v = first(n)
        num = [q*v['grid'] for q in v['exact']]
        check(all(x.denominator == 1 for x in num), 'grid')
        writer.writerow([n, len(str(v['grid']))-1, *num, *decimal_cell(v['travel']),
                         *decimal_cell(v['coefficient'])])
    return stream.getvalue()


def errors(B, r):
    """The lower and upper coefficients used for a winning power."""
    check(B > 0 and r >= 2, 'bounds require a power branch')
    E = 4**B
    fee = 0
    for _ in range(r):
        fee = (E+1)*fee+4*E
    return (r+2)*(B+1)**(r-1)+16*(B+1)**(r-2), fee+4*(E+6)


def radius(B, r):
    C = (r+1)**(r+1)*sum(errors(B, r)+errors(B, r+1))
    return C*B+4


def fine_limit(B):
    E, D = previous.constants(B)
    reserve = Q(1, 2*(2*E)**B)
    return min(Q(1, 32), Q(1, E*D), Q(1, 4*E), reserve/(4*E), reserve**2/(4*E*E))


@lru_cache(maxsize=256)
def tests(r, places):
    """Conditions on N=n-1. All thresholds in this routine are strict.

    The margin tests at gamma +- DELTA give Only at the two ends. Between
    them there is one switch. Bounding its weight by the upper sample lets
    us use Fine and corrected_offset. The last two tests keep every probe
    with absolute displacement <=3 positive and inside the same window.
    """
    check(2 <= r <= 32 and 1 <= places <= 1000, 'rank 2..32 and places 1..1000')
    g = previous.junction(r)
    _, b, B, _ = previous.endpoints(r, DELTA)
    return (Q(previous.sufficient(r, DELTA)-2), b/fine_limit(B)**2,
            (radius(B, r)*10**places)**2/g, 9/g, 81*g/DELTA**2)


def exponent(r, places):
    """Smallest L for which N=2^L passes this particular list of tests."""
    bound = max(tests(r, places))
    L = int(bound).bit_length()
    N = 1 << L
    check(N//2 <= bound < N, 'power of two')
    g = previous.junction(r)
    lo, hi = previous.validate(r, DELTA, N+1)
    B = int(hi)+1
    E, D = previous.constants(B)
    rho = Q(1, 2*(2*E)**B)
    q = hi/N
    check(q < Q(1, 32)**2 and (E*D)**2*q < 1, 'small')
    check((4*E)**2*q < min(rho**2, rho**4/E**2), 'link charges')
    check(radius(B, r)**2 < N*g/10**(2*places), 'translated error')
    check((9**2)*g/N < min((g-lo)**2, (hi-g)**2) and 9 < g*N, 'test weights')
    return L


def certificate_table():
    stream = io.StringIO()
    w = csv.writer(stream, lineterminator='\n')
    w.writerow(['r','gamma','B']+['L_'+str(d) for d in PLACES])
    for r in range(2, 33):
        g = previous.junction(r)
        w.writerow([r, g, int(g+DELTA)+1, *(exponent(r,d) for d in PLACES)])
    return stream.getvalue()


def chain(gaps):
    """Endpoint and internal sites only. Return a sparse vector and
    the coefficients contributed by the two boundary choices."""
    d = tuple(gaps)
    r = len(d)
    check(r >= 2 and min(d) > 0, 'at least two positive gaps')
    pos = [0]
    for w in d:
        pos.append(pos[-1]+w)
    digits = [d[0]]+[d[j-1]+d[j]+(j == 1)+(j == r-1) for j in range(1, r)]+[d[-1]]
    check(sum(digits) == 2*(pos[-1]+1), 'sum vector')
    k = prod(d[1:-1])
    counts = {2*r: 4*k, 2*r+1: 2*(d[0]+d[-1]-2)*k,
              2*r+2: (d[0]-1)*(d[-1]-1)*k}
    return dict(zip(pos, digits, strict=True)), {h: c for h, c in counts.items() if c}


def check_chains():
    """Compare a proposed contribution with a complete independent census."""
    total = exact = pairs = 0
    for n in range(3, 9):
        strips, words = census(n)
        pairs += strips**2
        for r in range(2, n):
            for middle in combinations(range(1, n-1), r-1):
                p = (0, *middle, n-1)
                gaps = tuple(y-x for x, y in zip(p, p[1:]))
                vec, contributions = chain(gaps)
                v = tuple(vec.get(i, 0) for i in range(n))
                check(v in words, 'missing witness')
                check(all(words[v][h] >= c for h, c in contributions.items()), 'boundary count')
                total += 1
                exact += words[v] == contributions
    return total, exact, pairs


def rounded(n, r, z):
    """Lower comparison at the actual integer gaps. No vector of size n is built."""
    z = Q(z)
    t, X = z*z, (n-1)*z*z
    B = int(n*t)+1
    check(2 <= r <= 32 and n-1 >= r*r and r <= X <= 100, 'range')
    check(0 < z and 4*z*4**B <= 1, 'regime')
    k = (n-1)//r+1
    d = n-1-(r-1)*k
    vec, c = chain([d]+[k]*(r-1))
    check(max(vec) == n-1 and len(vec) == r+1, 'sites')
    value = (2*z+(d-1)*t)*(2*z+(k-1)*t)*(k*t)**(r-2)
    check(value == sum(a*z**(h-2) for h,a in c.items()), 'polynomial')
    y = previous.branch(X+4*z, r)
    check(value <= y <= value+errors(B, r)[0]*t, 'rounding estimate')
    return value, y


def check_rounding():
    total = 0
    for r in range(2, 33):
        x = previous.junction(r)
        D = 4**(int(x)+3)
        start = int(x*D**2)//r*r
        for j in range(r):
            rounded(start+j+1, r, Q(1,D))
            total += 1
    return total


def core(a, b, s):
    return [(p, s-p) for p in range(a+1,b+1) if a < s-p <= b]


def edge_check(j, i, k, s, t):
    """Count edges between all past and ready states, not just inner states."""
    check(0 <= j < i < k and s < t, 'cut data')
    l, r = core(j,i,s), core(i,k,t)
    check(l and r, 'empty core')
    d = i-j-len(l)+k-i-len(r)
    left = [(p,s-p) for p in range(j+1,s-j)]
    right = [(q,t-q) for q in range(k+1) if 0 <= t-q <= k]
    count = sum((a == c and b <= i < e) or (b == e and a <= i < c)
                for a,b in left for c,e in right)
    check(len(l) <= i-j and len(r) <= k-i and count <= 4*d, 'cost')
    return count, d


def edge_table():
    total = largest = events = 0
    for j,i,k in combinations(range(13),3):
        for s in range(2*j+2,2*i+1):
            for t in range(2*i+2,2*k+1):
                c,d = edge_check(j,i,k,s,t)
                total += 1
                events += c
                if d:
                    largest = max(largest,Q(c,d))
    return total, events, largest


def run(write=False):
    a, b = first_table(), certificate_table()
    for name,data in [('shift-first', a), ('shift-powers', b)]:
        path = OUT/(name+'.csv')
        if write:
            path.write_text(data, encoding='ascii', newline='\n')
        check(path.read_text('ascii') == data, 'CSV mismatch '+name)
    print('First crossing enclosures', len(LENGTHS))
    print('Travel at 1429155', *decimal_cell(first(FIRST)['travel']))
    print('Sharpness ratio at 10^40', *decimal_cell(first(10**40)['coefficient']))
    print('Later-switch certificates', 31*len(PLACES), 'at ranks 2 through 32')
    print('For r = 2, B = 7, radius', radius(7,2), 'fine cutoff', fine_limit(7))
    print('N = 2^L is sufficient at rank 2, L =', *(exponent(2,d) for d in PLACES))
    print('Rounded witnesses', check_rounding())
    a,b,c = check_chains()
    print('Small chains', a, 'exact', b, 'ordered pairs', c)
    a,b,c = edge_table()
    print('Neighboring cuts', a, 'one-row edges', b, 'largest observed ratio', c)
    print('All transition-shift checks passed')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--first', type=int, metavar='N', help='strip length')
    mode.add_argument('--rank', type=int, metavar='R', help='switch rank from 2 to 32')
    mode.add_argument('--write', action='store_true', help='regenerate both tables')
    p.add_argument('--places', type=int, help='error 10^(-D) in travel, only with --rank')
    args = p.parse_args()
    if args.places is not None and args.rank is None:
        p.error('--places requires --rank')
    if args.first is not None:
        data = first(args.first)
        print('Length',data['n'])
        print('Exact crossing enclosure', *data['exact'])
        for key in ('nominal','translated','exact','travel','coefficient'):
            print(key, *decimal_cell(data[key], len(str(data['n']))+16 if key in
                       ('nominal','translated','exact') else 24))
    elif args.rank is not None:
        r,d = args.rank, 6 if args.places is None else args.places
        L = exponent(r,d)
        print('Switch',r, 'gamma', previous.junction(r))
        print(f'For n >= 2^{L}+1, absolute difference of travel from 2 is < 10^(-{d}).')
        print(f'The nominal sample has only {r+2} positive sites in each maximizer.')
    else:
        run(args.write)


if __name__ == '__main__':
    main()
