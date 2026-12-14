"""Independent finite checks for the mirror, marked entries, and A380971.

Run after downloading the repository, with Python 3.10+ and no third-party
dependencies. The optional --tables directory should contain the original
A380944.seq, A380971.seq and A380179.seq files from the cited OEIS snapshot.
The Lean build and all proof terms are independent of these tests.
"""
import argparse
from fractions import Fraction
from functools import cache, reduce
from itertools import islice
from math import comb, factorial, gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from verify import check, digits, gaussian, marked, mo_count, product, second


def mirror(n, w):
    """Exactly w bits, including leading zeros."""
    if w == 0:
        return 0
    word = format(n, f"0{w}b")[-w:]
    return int(word[::-1].translate(str.maketrans("01", "10")), 2)


def splice(x, y):
    return (x << y.bit_length()) + mirror(y, y.bit_length())


def read_value(v, i):
    return v[i] if i < len(v) else 0


def via_interpolation(bound, max_k):
    """Build the rectangle by rational elimination and A329369's low-bit rule."""
    result = [[] for _ in range(bound)]
    for k in range(max_k+1):
        coefficients = gaussian(k)

        def residual(n):
            terms = sum(r*mo_count((2*n+1) << j) for j, r in enumerate(coefficients))
            return Fraction(mo_count((2*n+1) << k)) - terms

        den = residual((1 << k) - 1)
        check(den, factorial(k+1)**2, ("denominator", k))
        for n, v in enumerate(result):
            r = residual(n) / den
            check(r, read_value(digits(n), k), ("interpolation", n, k))
            check(r.denominator, 1, ("integrality", n, k))
            v.append(r.numerator)
    return result


def gram(width=9):
    size = 1 << width
    rows = via_interpolation(size, width)
    print(f"OK  {size*(width+1):,} interpolation entries from rational systems")
    d = [factorial(k)*factorial(k+1) for k in range(width+1)]
    diag = [mo_count(splice(x, x)) for x in range(size)]
    samples = 0
    for x in range(size):
        for y in range(size):
            xy = mo_count(splice(x, y))
            val = sum(a*b*c for a, b, c in zip(d, rows[x], rows[y]))
            check(xy, val, ("splice", x, y))
            det = diag[x]*diag[y]-xy**2
            check(det == 0, x == y, ("zero gap", x, y))
            if x != y:
                check(det >= d[max(x.bit_count(), y.bit_count())], True, ("bound", x, y))
            check(det == 2, sorted((x,y)) in ([0,1],[1,2]), ("minimizers", x, y))
            if x < 64 and y < 64:
                minors = sum(d[i]*d[j]*(rows[x][i]*rows[y][j]-rows[x][j]*rows[y][i])**2
                             for j in range(width+1) for i in range(j))
                check(det, minors, ("squares", x, y))
                samples += 1
    print(f"OK  {size**2:,} ordered pairs, {samples:,} explicit sums of squares")
    mo_count.cache_clear()


def row_properties(width=16):
    seen = set()
    strict = 0
    for n in range(1 << width):
        v = digits(n)
        common = reduce(gcd, v)
        normalized = tuple(t // common for t in v)
        check(normalized not in seen, True, ("row recovery", n))
        seen.add(normalized)
        check(len(v), n.bit_count()+1, ("length", n))
        check(all(t > 0 for t in v), True, ("support", n))
        for j in range(1, len(v)-1):
            check(j*v[j]**2 > (j+1)*v[j-1]*v[j+1], True, ("normalized shape", n, j))
            strict += 1
    for w in range(width+1):
        totals = [0]*(w+2)
        for n in range(1 << w):
            for i, v in enumerate(digits(n)):
                totals[i] += v
        for k, v in enumerate(totals):
            check(factorial(k)*v, factorial(w)*comb(w+1,k+1), ("column totals", w, k))
    print(f"OK  {len(seen):,} distinct normalized rows, {strict:,} strict triples, widths 0..{width}")


def tags(width=15):
    triples = ties = cuts = 0
    for n in range(1, 1 << width):
        poly = marked(n, n.bit_count())
        g = n.bit_length()-1-(n ^ (1 << (n.bit_length()-1))).bit_length()
        v = [poly[e] for e in sorted(poly)]
        check(sum(v), mo_count(n), ("mass", n))
        for i in range(n.bit_length()):
            w = n.bit_length()-i-1
            q = n >> w
            h = q.bit_count()
            unit = product(q//2)*factorial(h)
            dual = mirror(n,w)
            want = unit*read_value(digits(dual), h-1)
            check(poly.get(q//2, 0), want, ("cut", n, i))
            cuts += 1
        for i in range(1, len(v)-1):
            delta = v[i]**2-v[i-1]*v[i+1]
            check((delta >= 0, delta == 0), (True, i < g), ("log concavity", n, i))
            triples += 1
        for i in range(g):
            check(v[i+1], 2*v[i], ("doubling", n, i))
        peak = v.index(max(v))
        maxima = [j for j, a in enumerate(v) if a == v[peak]]
        check(maxima in ([peak], [peak, peak+1]), True, ("modes", n))
        check(peak >= g, True, ("peak lower bound", n))
        ties += len(maxima) == 2
        if n % 4 == 0 and (n//4).bit_count() == 2:
            s = (n//4).bit_length()
            check(maxima, [s-1,s], ("two ones", n))
        if n % 256 == 70 and (n//256).bit_count() == 3:
            s = (n//256).bit_length()
            check(maxima, [s-1,s], ("three ones", n))
    print(f"OK  {cuts:,} cuts of {(1 << width)-1:,} tagged polynomials, {triples:,} triples, {ties:,} ties")
    count = 0
    for q in range(1, 128):
        h = q.bit_count()
        unit = product(q//2)*factorial(h)
        for w in range(9):
            vals = [marked(n, n.bit_count()).get(q//2,0)
                    for n in range(q << w, (q+1) << w)]
            check(sum(vals), factorial(w+1)*comb(w,h-1)*product(q//2), ("cut sum", q, w))
            check(gcd(*vals), unit if w >= h-1 else 0, ("cut gcd", q, w))
            if w >= h-1:
                check(vals[mirror((1 << (h-1))-1, w)], unit, ("witness", q, w))
            count += 1
    print(f"OK  {count:,} full suffix blocks, totals, gcds and witnesses")
    marked.cache_clear()
    digits.cache_clear()
    mo_count.cache_clear()


@cache
def aux(n):
    """A380944 in printed column order, including column zero."""
    if n == 0:
        return (1,)
    p = n // 2
    v = aux(p)
    odds = tuple(a+b for a,b in zip(v+(0,), (0,)+v))
    if n & 1:
        return odds
    return (1,) + tuple((p.bit_count()-j+1)*odds[j] for j in range(1,len(v)))


def b(n):
    return aux(n)[-1]


@cache
def polynomial(n):
    """Read the defining row polynomial literally, including its constant term."""
    if n == 0:
        return (0,)
    p = n//2
    old = polynomial(p)
    if n & 1:
        return (0,) + old
    # (x+1)^r - x^r via repeated multiplication, without a binomial oracle.
    part = [1]
    r = p.bit_count()
    for _ in range(r):
        part = [x+y for x,y in zip([0]+part, part+[0])]
    part.pop()
    return (0,) + tuple(r*v + j*old[j] for j,v in enumerate(part,1))


def triangle(n,k):
    return -comb(n+1,k) + sum(
        Fraction((i+1)**(n-i+j)*(-1)**(k-i), factorial(j)*factorial(k-i))
        for i in range(k+1) for j in range(i+2))


def row_projection():
    count = 0
    for k in range(4096):
        w = k.bit_count()
        for m in range(9):
            lhs = b((2*k+1) << m)
            shift = sum((i+1)**m*v*(-1)**(w-i)
                        for i,v in enumerate(polynomial(k)) if i > 0)
            raw = b(((1 << w)-1) << m) + shift
            repaired = b(((1 << (w+1))-1) << m) + shift
            check(lhs, repaired, ("first corrected", k,m))
            check((lhs == raw, lhs > raw), (m==0,m>0), ("first range", k,m))
            count += 1
    for m in range(25):
        for r in range(19):
            expected = (r+1)**m - r*factorial(r)*sum(second(j,r+1) for j in range(r+1,m+1))
            check(b(((1 << r)-1) << m), expected, ("all ones", m,r))
    print(f"OK  A380971 first sum and exact range, {count:,} cases, {25*19} all-ones checks")
    count = 0
    for n in range(1,17):
        raw = [0]*n
        repaired = [0]*n
        for i in range(1 << (n+1)):
            w = i.bit_count()
            for j,v in enumerate(polynomial(i)[1:n+1],1):
                term = (-1)**(w-j)*v
                if w <= j:
                    raw[j-1] += term
                if j <= w:
                    repaired[j-1] += term
        for k in range(n):
            lhs = triangle(n,k)
            check(repaired[k], lhs, ("second corrected", n,k))
            check((raw[k] == lhs, raw[k] > lhs), (n == k+1,n>k+1), ("second range", n,k))
            count += 1
    print(f"OK  A380971 second sum against the rational double sum, {count} cases through n=16")


def compare_oeis(path):
    rules = {"380944": (b(n) for n in range(1000)),
             "380971": (t for n in range(1000) if n & (n+1) for t in polynomial(n)[1:]),
             "380179": (triangle(n,k) for n in range(100) for k in range(n+1))}
    for seq, formula in rules.items():
        p = path / f"A{seq}.seq"
        terms = [int(v) for line in p.read_text(encoding="utf8").splitlines()
                 if line[:2] in ("%S","%T","%U") for v in line.split()[2].split(",") if v]
        if not terms:
            raise ValueError(f"No reference terms in {p}")
        check(list(islice(formula,len(terms))), terms, ("OEIS",seq))
        print(f"OK  OEIS A{seq}, {len(terms):,} terms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, help="Directory holding the three original .seq files")
    args = parser.parse_args()
    gram()
    row_properties()
    tags()
    row_projection()
    if args.tables is not None:
        compare_oeis(args.tables)
