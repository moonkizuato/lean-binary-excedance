"""An independent integer check of the Gram determinant formula and equality cases.

Use Python 3.10+ without -O. Default checks all 1,148,984 subsets of the 32
canonical words of length at most five. --quick uses length at most four.
The primary kernel is obtained by Boolean inversion of upper excedance counts.
All principal determinants are computed by summing signed cycle covers.
"""
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, permutations
from math import comb, factorial as fac, prod
import argparse
import sys

if not __debug__:
    raise RuntimeError("Run without -O. All verification comparisons must be enabled.")


def word(i):
    return format(i, 'b') if i else ''


def star(w):
    return ''.join('1' if x == '0' else '0' for x in reversed(w))


@cache
def counts(n):
    # Bit i (starting at 0) denotes the strict excedance at position i+1.
    # Force these positions, filling the rightmost first. All previously
    # consumed images were eligible at the next (smaller) position.
    N = 1 << (n-1)
    a = []
    for mask in range(N):
        used, term = 0, 1
        for i in range(n-2, -1, -1):
            if (mask >> i) & 1:
                term *= n - i - 1 - used
                used += 1
        a.append(term * fac(n-used))
    # Boolean Moebius inversion from "at least" to the exact set.
    for i in range(n-1):
        bit = 1 << i
        for m in range(N):
            if not m & bit:
                a[m] -= a[m | bit]
    assert min(a) >= 1 and sum(a) == fac(n)
    return tuple(a)


def A(w):
    return counts(len(w)+1)[int(w[::-1] or '0', 2)]


def check_raw():
    for n in range(1,10):
        h = Counter(sum(1 << i for i, y in enumerate(p) if y > i)
                    for p in permutations(range(n)))
        assert tuple(h[m] for m in range(1 << (n-1))) == counts(n)
    print('PASS direct permutations n=1..9 vs Boolean inversion', flush=True)


@cache
def coeff(w):
    # Entry j is the ordinary power coefficient of Y^(j+1).
    if w == '':
        return (1,)
    v = coeff(w[:-1])
    if w[-1] == '1':
        return (0,) + v
    return tuple(sum(v[j]*comb(j+1,i) for j in range(i,len(v))) for i in range(len(v)))


@cache
def s(r,i):
    # Surjections by inclusion/exclusion divided by (i+1)!.
    if i > r:
        return 0
    c = sum((-1)**(i+1-j) * comb(i+1,j) * j**(r+1) for j in range(i+2))
    assert c % fac(i+1) == 0
    return c//fac(i+1)


def trans(c):
    return tuple(sum(c[j]*s(j,i) for j in range(i,len(c))) for i in range(len(c)))


def d(i):
    return fac(i)*fac(i+1)


@cache
def D(k):
    return prod(map(d,range(k)))


@cache
def target(k,r):
    return D(k-1)*sum(d(i)*s(r,i)**2 for i in range(k-1,r+1))


def inner(x,y):
    return sum(d(i)*p*q for i,(p,q) in enumerate(zip(x,y)))


def patterns(m):
    # The cycle through the greatest vertex uses a chosen subset of the others.
    return [(C,tuple(i for i in range(m) if i not in C),(-1)**len(C))
            for t in range(m+1) for C in combinations(range(m),t)]


def principal(K, upper):
    """All principal minors of orders at most upper, without division or rank tests.

    For a fixed root h and subset B of smaller vertices, paths[B][j] is
    the sum of h-to-B[j] paths visiting exactly B once after leaving h.
    Closing them gives the sum of weights of cycles on B union {h}.
    Every permutation has just one cycle through h, of sign (-1)^len(B).
    """
    dets = {():1}
    pats = [patterns(i) for i in range(upper)]
    for h in range(len(K)):
        paths, cyc = {}, {():K[h][h]}
        dets[(h,)] = K[h][h]
        yield (h,), K[h][h]
        for m in range(1,min(h+1,upper)):
            for B in combinations(range(h),m):
                weights = []
                for j,z in enumerate(B):
                    R = B[:j]+B[j+1:]
                    if not R:
                        weights.append(K[h][z])
                    else:
                        weights.append(sum(v*K[y][z] for y,v in zip(R,paths[R])))
                if m+1 < upper:
                    paths[B] = tuple(weights)
                cyc[B] = sum(v*K[z][h] for z,v in zip(B,weights))
                val = 0
                for C,R,sgn in pats[m]:
                    val += sgn*cyc[tuple(B[j] for j in C)]*dets[tuple(B[j] for j in R)]
                S = B+(h,)
                if len(S) < upper:
                    dets[S] = val
                yield S,val


def check_all(length):
    W = [word(i) for i in range(1<<length)]
    wt = [w.count('1') for w in W]
    kernel = [[A(u+star(v)) for v in W] for u in W]
    C = [coeff(w) for w in W]
    T = [trans(c) for c in C]
    for i,u in enumerate(W):
        for j,v in enumerate(W):
            assert kernel[i][j] == inner(T[i],T[j]) == kernel[j][i], (u,v)

    @lru_cache(maxsize=60000)
    def poly_det(S):
        if not S:
            return 1
        m = len(S)-1
        return sum((-1)**(m+j)*C[u][m]*poly_det(S[:j]+S[j+1:])
                   for j,u in enumerate(S) if wt[u] >= m and C[u][m])

    def unit(S):
        return all(wt[i] < len(S) for i in S) and abs(poly_det(S)) == 1

    zero = pos = minima = 0
    min_by_kr, best, worst = Counter(), {}, {}
    for S,g in principal(kernel,6):
        k = len(S)
        if k == 1:
            assert g == kernel[S[0]][S[0]]
            continue
        r = max(wt[u] for u in S)
        assert g >= 0 and g % D(k) == 0
        assert r >= k-1 or g == 0
        if g:
            pos += 1
            assert g >= target(k,r), (S,g,k,r)
            best[k,r] = min(best.get((k,r),g),g)
            worst[k,r] = max(worst.get((k,r),g),g)
        else:
            zero += 1
        attains = g > 0 and g == target(k,r)
        if r == k-1:
            predicts = unit(S)
        elif r >= k:
            top = (1<<r)-1
            predicts = top in S and unit(tuple(u for u in S if u != top))
        else:
            predicts = False
        assert attains == predicts, (S,g,k,r)
        if k == 2:
            assert g > 0
            assert (g == 2) == (S == (0,1) or S == (1,2))
        if attains:
            minima += 1
            min_by_kr[k,r] += 1
            if len({wt[u] for u in S}) == k:
                assert S == tuple((1<<j)-1 for j in range(k-1))+((1<<r)-1,)
    assert pos+zero == sum(comb(len(W),i) for i in range(2,7))
    assert all(best[k,r] == target(k,r) for k in range(2,min(length+1,6)+1)
               for r in range(k-1,length+1))
    print('PASS all ordered kernel entries',len(W)**2,'through size',2*length+1)
    print('PASS all subsets',zero+pos,'zero',zero,'positive',pos,'minimizers',minima)
    print('k  r  min  count_of_minimizers  max_in_sample')
    for (k,r),v in sorted(best.items()):
        print(k, r, v, min_by_kr[k,r], worst[k,r])
    if length == 5:
        assert (zero,pos,minima) == (908155,240829,1340)
    print('PASS exact minimum, divisibility, equality iff, all pair and distinct-weight tests',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--quick', action='store_true')
    args = parser.parse_args()
    print('Python',sys.version.split()[0])
    check_raw()
    check_all(4 if args.quick else 5)
