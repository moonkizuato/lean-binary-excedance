"""Test the interpolation theorem using maximal minors (Python 3.10+).

An N by (D+1) integer matrix is onto over Z precisely when it has N-row
rank and its N-row minors have gcd one. The scripts do not invoke Lean.
"""
from collections import Counter
from itertools import combinations
from math import comb, factorial, gcd, prod
from pathlib import Path
import argparse
import io
import csv
from verify import det, require

DATA = Path(__file__).resolve().parents[1] / 'evidence'


def binomials(x, length):
    line = [1]
    for j in range(1,length):
        q,r = divmod(line[-1]*(x+1-j),j)
        require(r == 0, 'nonintegral binomial coefficient')
        line.append(q)
    return line


def indices(Y, shift):
    """Use the original integers shifted into a second, signed coordinate grid."""
    n = len(Y)
    require(n > 0 and all(x<y for x,y in zip(Y,Y[1:])), 'sorted distinct nodes required')
    full = [binomials(x+shift,n+1) for x in Y]
    digits = []
    for j in range(n+1):
        digits.append(abs(det([v[:j]+v[j+1:] for v in full])))
    index = gcd(*digits)
    base = prod(x-y for j,x in enumerate(Y) for y in Y[:j])
    den = prod(factorial(i) for i in range(n))
    require(digits[-1]*den == base, 'Vandermonde normalization')
    require(index > 0, 'rank')
    return digits[-1], index


def labels(M):
    if M == 0:
        yield (0,)
        return
    for m in range(M):
        for interior in combinations(range(1,M),m):
            yield (0,)+interior+(M,)


def frontier(Y, index):
    """Check both endpoint divisibilities and folded gcd obstruction."""
    M = Y[-1]
    N = len(Y)
    require(M > N, 'need nontrivial holes')
    s = M-N
    cap = index*factorial(N)
    low,high = prod(Y[1:]), prod(M-x for x in Y[:-1])
    require(cap % low == cap % high == 0, 'endpoints')
    holes = sorted(set(range(1,M)).difference(Y),key=lambda t:min(t,M-t))
    b = [comb(M,t) for t in holes]
    G = prod(gcd(u,v) for u,v in zip(b,b[1:]))
    R = prod(comb(M,i) for i in range(s))
    require((index*R) % G == 0, 'folded product divisibility')
    if max(low,high) <= factorial(N):
        require(G > R and M < 2*N, 'strict bound from endpoint sizes')
        return True
    return False


def complement(Y,D):
    """Positive Smith index from the omitted points, by a product formula."""
    M = Y[-1]
    require(Y[0] == 0 and len(Y)-1 <= D <= M, 'invalid complementary range')
    T = sorted(set(range(M+1)).difference(Y))
    s = M-D
    bottom = prod(factorial(i)*comb(M,i) for i in range(s))
    value = 0
    for U in combinations(T,s):
        numerator = prod(comb(M,u) for u in U)*prod(u-v for i,u in enumerate(U) for v in U[:i])
        q,r = divmod(numerator,bottom)
        require(r == 0, 'nonintegral complement')
        value = gcd(value,q)
    require(value >= 1, 'singular complement')
    return value


def all_degrees(limit):
    count, checks = 0, 0
    for M in range(limit+1):
        for Y in labels(M):
            B = [binomials(y-(M+1)//2,M+1) for y in Y]
            for D in range(len(Y)-1,M+1):
                index = 0
                for c in combinations(range(D+1),len(Y)):
                    index = gcd(index,det([[row[t] for t in c] for row in B]))
                    checks += 1
                require(index == complement(Y,D), 'index from complementary minors')
                count += 1
    return count, checks


def powers():
    families = set()
    for p,q in combinations([2,3,5,7,11,13,17,19,23,29,31],2):
        for a in range(1,9):
            for b in range(1,9):
                u,v = p**a,q**b
                M = u*v
                if M > 5000:
                    break
                require(gcd(M,comb(M,u),comb(M,v)) == 1, 'three omitted points')
                require(comb(M,u)%p == v%p and comb(M,v)%q == u%q, 'Lucas residues')
                require(M not in families,'duplicate height')
                families.add(M)
    return len(families),max(families)


def extras():
    # Test the degree-three exception on a signed grid with arbitrary ordinates.
    for t in range(-20,21):
        for h,k in [(-5,3),(0,1),(2**87,-2**99)]:
            def cubic(z):
                _,x,y,w = binomials(z-t,4)
                return h+(k-h)*(x+y-w)
            require(cubic(t) == h and cubic(t+6) == k, 'two-point extension')
    for M in range(1,101):
        # At two nodes, all nonconstant binomial entries are maximal minors.
        x = binomials(M,M+1)
        for degree in range(1,M+1):
            L = 1
            for j in range(1,degree+1):
                L = L*j//gcd(L,j)
            require(gcd(*x[1:degree+1]) == M//gcd(M,L), 'two-label index')
    for M in (2**34+9,10**30+5,2**127-1):
        for N in range(2,7):
            Y = tuple(range(N-1))+(M,)
            a,b = indices(Y,-M//2)
            require(a > 1 and b > 1, 'wide grids')


def run(limit):
    cases = []
    for M in range(limit+1):
        acc = Counter()
        for Y in labels(M):
            N = len(Y)
            lo,hi = indices(Y,0)
            shift = -(M+1)//2
            require((lo,hi) == indices(Y,shift), 'translation invariance')
            require((lo == 1) == (M <= N-1), 'degree N-1')
            require((hi == 1) == (M <= N), 'degree N')
            acc['grids'] += 1
            acc['minors'] += 2*(N+1)
            acc['square'] += int(lo == 1)
            acc['one_extra'] += int(hi == 1)
            if M > N:
                acc['beyond'] += 1
                acc['endpoint_survivors'] += int(frontier(Y,hi))
        cases.append([M]+[acc[t] for t in ['grids','minors','square','one_extra',
                                          'beyond','endpoint_survivors']])
    extras()
    return cases


def evidence(write):
    cases = run(14)
    extra = all_degrees(9)
    family = powers()
    out = io.StringIO()
    table = csv.writer(out,lineterminator='\n')
    table.writerow(('diameter','grids','minor_determinants','degree_N_minus_one',
                    'degree_N','beyond_N','both_endpoint_sizes_pass'))
    table.writerows(cases)
    data = out.getvalue().encode()
    path = DATA/'interpolation.csv'
    if write:
        path.write_bytes(data)
    require(path.read_bytes() == data, 'interpolation.csv')
    totals = list(map(sum,zip(*cases)))
    print('OK ',totals[1],'normalized grids,',totals[2],'direct determinants in two coordinates')
    print('OK ',totals[5],'wide sets,',totals[6],'survived the two endpoint size tests')
    print('OK ',extra[0],'point-set/degree pairs,',extra[1],'additional determinants')
    print('OK ',family[0],'three-hole grids, largest diameter',family[1])
    print('OK  Degree-three counterexample, two-point checks and sparse large diameters.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='Regenerate the CSV.')
    evidence(cli.parse_args().write)
