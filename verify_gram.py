"""Exact finite checks of the sharp Gram determinant bounds. Python 3.10+, standard library.

Run python verify_gram.py, or add --quick to restrict the exhaustive checks.
The determinant under test uses only permutation counts and word reduction.
Rows appear on the prediction side, for checking the equality criterion.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import factorial, prod
from random import Random
import argparse


def ensure(test, *data):
    if not test:
        raise AssertionError(data)


def word(x):
    return bin(x)[2:] if x else ""


def dual(x):
    return word(x)[::-1].translate(str.maketrans("01", "10"))


@cache
def count(w):
    """Deletion and adjacent interchange. Does not use the Gram factorization."""
    v = w.lstrip("0").rstrip("1")
    if not v:
        return 1
    a, b = v.split("10", 1)
    return count(a + "01" + b) + count(a + "0" + b) + count(a + "1" + b)


def check_counts(bits):
    n = 0
    for m in range(bits + 1):
        counts = Counter()
        for p in permutations(range(m + 1)):
            code = 0
            for i in range(m):
                code = 2 * code + int(p[i] > i)
            counts[code] += 1
            n += 1
        for x in range(1 << m):
            ensure(count(word(x).zfill(m)) == counts[x], "permutation", x, m)
    print(f"Permutation check: {n:,} permutations, up to {bits+1} letters")


@cache
def row(x, q=1):
    if not x:
        return (1,)
    v = row(x // 2, q)
    weights = [1]
    for _ in v:
        weights.append(1 + q * weights[-1])
    if x % 2:
        return tuple(weights[i] * a + b for i, (a, b)
                     in enumerate(zip(v+(0,), (0,)+v)))
    return tuple(weights[i] * (a + weights[i+1] * b) for i, (a, b)
                 in enumerate(zip(v, v[1:]+(0,))))


@cache
def d(i):
    return factorial(i)*factorial(i+1)


@cache
def s(r, i):
    """Stirling number S(r+1,i+1), by inclusion-exclusion."""
    from math import comb
    a = sum((-1)**(i+1-u)*comb(i+1,u)*u**(r+1) for u in range(i+2))
    b, rem = divmod(a, factorial(i+1))
    ensure(rem == 0, r, i)
    return b


@cache
def D(k):
    return prod(d(i) for i in range(k))


@cache
def minimum(k, r):
    return D(k-1)*sum(d(i)*s(r,i)**2 for i in range(k-1,r+1))


def det(matrix):
    """Bareiss elimination with a row pivot, no floating-point rounding."""
    a = [list(v) for v in matrix]
    n = len(a)
    prev = sign = 1
    for j in range(n-1):
        if not a[j][j]:
            p = next((i for i in range(j+1, n) if a[i][j]), None)
            if p is None:
                return 0
            a[p], a[j] = a[j], a[p]
            sign = -sign
        b = a[j][j]
        for i in range(j+1, n):
            f = a[i][j]
            for h in range(j+1, n):
                z = b*a[i][h] - f*a[j][h]
                a[i][h], rem = divmod(z, prev)
                ensure(rem == 0, "Bareiss", j, z, prev)
        prev = b
    return sign*a[-1][-1] if n else 1


@cache
def entry(x, y):
    return count(word(x)+dual(y))


def gram(xs):
    return [[entry(x,y) for y in xs] for x in xs]


def unimodular(xs):
    k = len(xs)
    if any(x.bit_count() >= k for x in xs):
        return False
    return abs(det([row(x)+(0,)*(k-len(row(x))) for x in xs])) == 1


def attains(xs, r):
    k = len(xs)
    if r < k-1:
        return False
    if r == k-1:
        return unimodular(xs)
    top = (1 << r) - 1
    return top in xs and unimodular(tuple(x for x in xs if x != top))


def test(xs):
    r = max(x.bit_count() for x in xs)
    k = len(xs)
    g = det(gram(xs))
    ensure(g >= 0 and g % D(k) == 0, "sign/divisor", xs, g)
    ensure(g == 0 or (r >= k-1 and g >= minimum(k,r)), "bound", xs, g)
    ensure((g > 0 and g == minimum(k,r)) == attains(xs,r), "equality", xs, g)
    return g, r


def families(bits, trials):
    pos = zero = sharp = 0
    cells = {}
    for k in range(2, bits+2):
        for xs in combinations(range(1 << bits), k):
            g, r = test(xs)
            if g:
                pos += 1
                cells[k,r] = min(g, cells.get((k,r), g))
                sharp += int(g == minimum(k,r))
            else:
                zero += 1
    for k in range(2, bits+2):
        for r in range(k-1, bits+1):
            ensure(cells[k,r] == minimum(k,r), k, r, cells)
    print(f"All subsets at width {bits}, orders 2..{bits+1}: {pos+zero:,} total,"
          f" {zero:,} singular, {pos:,} positive, {sharp:,} attaining the bound")
    for k in range(2, bits+2):
        print(" k =", k, " minima by r:", {r: cells[k,r] for r in range(k-1,bits+1)})
    if bits == 5:
        ensure((zero, pos, sharp) == (908155, 240829, 1340), "subset totals", zero, pos, sharp)
    # Larger nonzero examples and witnesses, including repeated weights.
    for k in range(2,10):
        for r in range(k-1,15):
            witness = tuple(2**i-1 for i in range(k-1)) + (2**r-1,)
            ensure(test(witness)[0] == minimum(k,r), witness)
    rng = Random(241215)
    for _ in range(trials):
        k = rng.randint(2,7)
        test(tuple(rng.sample(range(1 << 9), k)))
    print(f"Larger witnesses through order 9 and weight 14, plus {trials:,} seeded subsets")


def check_rows(bits):
    from fractions import Fraction
    for q in (0, Fraction(1,2), 1, 2):
        normalized = set()
        for x in range(1 << bits):
            v = row(x,q)
            a, b, f = 1, 1, 0
            for value in v:
                f += b * value
                b *= -a
                a = 1 + q*a
            ensure(f == (0 if x % 2 else row(x // 2,q)[0]), "decoder", q, x)
            normalized.add(tuple(Fraction(j,v[0]) for j in v))
            if q == 1:
                r = len(v)-1
                ensure(v[0] == count(word(x)), "row", x)
                for i in range(r):
                    value = v[i] - v[r]*s(r,i)
                    ensure(value >= 0 and (value == 0) == (x == 2**r-1),
                           "Stirling comparison", x, i, value)
        ensure(len(normalized) == 1 << bits, "collision", q)
    print(f"Decoder: {1<<bits:,} words each at q = 0, 1/2, 1, 2")
    for x in range(64):
        for y in range(64):
            dot = sum(d(i)*u*v for i,(u,v) in enumerate(zip(row(x),row(y))))
            ensure(dot == entry(x,y) == entry(y,x), "kernel", x, y)
    ensure(gram((0,1,2)) == [[1,1,3],[1,3,7],[3,7,17]], "singular example")
    ensure(test((0,1,2))[0] == 0, "singular example")
    ensure(test((0,1,3))[0] == 24, "sharp example")
    ensure(test((3,5))[0] == 44, "exceptional pivot")
    ensure(test((0,31))[0] == 1441922, "weight-five minimum")
    ensure(test((3,5,6))[0] == 24, "unimodular triple")
    print("Gram identity: 4,096 ordered pairs; boundary examples passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--quick", action="store_true")
    quick = p.parse_args().quick
    check_counts(6 if quick else 8)
    check_rows(8 if quick else 12)
    families(4 if quick else 5, 100 if quick else 4000)
    print("All checks passed.")
