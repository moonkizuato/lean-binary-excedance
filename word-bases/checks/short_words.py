"""Independent checks for the two short words and two zeros theorems.

Use B columns for the literal word enumerations and polynomial coefficient
arrays for all unbounded sign cases. Only the Python standard library is used.
"""
from itertools import combinations
import sys

sys.dont_write_bytecode = True
from verify import ROOT, blocks, require


def triple(x, y, z):
    a, b, c = x
    d, e, f = y
    g, h, i = z
    return a*(e*i-f*h) + b*(f*g-d*i) + c*(d*h-e*g)


MIXED = ((2, 3, 5), (2, 3, 6), (1, 3, 6), (2, 5, 6), (4, 5, 6))
LEVEL = ((3, 5, 6), (3, 6, 10), (5, 6, 10), (5, 6, 20))
FOUR = LEVEL[:3] + ((9, 10, 12),)


def extend(base, j):
    return {tuple(sorted(((x+1) << j)-1 for x in row)) for row in base}


def catalogue(h, extra=5):
    require(h >= 2 and extra >= 3, "need height two and at least three extra bits")
    by_weight = {h: [], h-1: []}
    columns = {}
    for n in range(1, 1 << (h+extra)):
        w = n.bit_count()
        if w in by_weight:
            by_weight[w].append(n)
            columns[n] = blocks(n, h+1)[-3:][::-1]

    def unit(x, y, z):
        return abs(triple(columns[x], columns[y], columns[z])) == 1

    near = [x for x in by_weight[h] if x.bit_length() <= h+1]
    full = [x for x in by_weight[h] if x.bit_length() <= h+2]
    pairs = list(combinations(near, 2))
    result = []
    for w, base in [(h-1, MIXED), (h, LEVEL)]:
        found = {tuple(sorted((x, y, z))) for x, y in pairs for z in by_weight[w]
                 if z != x and z != y and unit(x, y, z)}
        require(found == extend(base, h-2), f"two short words at height {h}, weight {w}")
        result.append(found)
    all_four = {r for r in combinations(full, 3) if unit(*r)}
    require(all_four == extend(FOUR, h-2), f"four equal triples at height {h}")
    all_nine = result[0] | result[1]
    sizes = [sum(max(r).bit_length() <= h+t for r in all_nine) for t in range(4)]
    require(sizes == [0, 6, 8, 9], f"length counts at height {h}")
    return (*result, all_four)


# Sparse arrays of integer coefficients in two variables. The scaled rows
# below multiply the three ordinary coordinates by 1, 2, 6, respectively.
class Poly:
    def __init__(self, terms):
        self.coeff = {key: n for key, n in terms.items() if n}

    @staticmethod
    def of(p):
        return p if isinstance(p, Poly) else Poly({(0, 0): p})

    def __add__(self, other):
        out = self.coeff.copy()
        for key, n in self.of(other).coeff.items():
            out[key] = out.get(key, 0) + n
        return Poly(out)

    __radd__ = __add__

    def __mul__(self, other):
        out = {}
        for (i, j), a in self.coeff.items():
            for (u, v), b in self.of(other).coeff.items():
                key = i+u, j+v
                out[key] = out.get(key, 0) + a*b
        return Poly(out)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self

    def __pow__(self, exponent):
        require(type(exponent) is int and exponent >= 0, "invalid exponent")
        value = Poly.of(1)
        for _ in range(exponent):
            value *= self
        return value


def nonnegative(value, label):
    bad = {key: n for key, n in Poly.of(value).coeff.items() if n < 0}
    require(not bad, f"{label} has negative coefficients {bad}")


P, A, B, C = (1, 0, 0), (2, 2, 0), (3, 6, 6), (6, 30, 120)


def zero(k, v):
    a, b, c = v
    # The middle entry is always even on the four starting rows.
    return ((k+1)*a, k*(k+1)*a + k*b,
            k*(k-1)*(k+1)*a + 3*k*(k-1)*(b//2) + (k-1)*c)


def X(k):
    return zero(k, A)


def Y(k):
    return zero(k, B)


def W(k):
    return zero(k, C)


def pivot(d, v):
    return 2*v**2 + (3-2*d)*v + 1-2*d


def division(d, k, v):
    g = 2*(k+1)*(k+1+d)*(k+1+v) + 6*(k+1) + 2*d + 2*v + 3
    r = ((4*d+2-8*v)*k**2 + (4*d**2+12*d-3-(8*d+20)*v)*k
         + 8*d**2 + 10*d - 27 - (10*d+23)*v)
    return g, r, (pivot(d, v)-k)*g+r


def sign_tests():
    x, y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    checks = []
    k = 1+x
    checks.append(triple(P, X(k), X(k+1+y)))
    k = 2+x
    checks.extend([triple(B, X(k), X(k+1+y)), triple(B, X(1), X(2)),
                   triple(B, X(1), X(3)), -triple(B, X(1), X(4+y))])
    for start in (P, A):
        checks.extend([triple(start, X(1), Y(2+y)), triple(start, X(k), Y(k+y)),
                       -triple(start, X(k+1+y), Y(k))])
    t = 5+x
    checks.extend([triple(P, X(1), W(t)), triple(P, X(k), W(k+y)),
                   triple(P, X(t+1), W(t)), triple(P, X(t+2), W(t)),
                   -triple(P, X(t+3+y), W(t))])
    for r, value in enumerate(checks, 1):
        nonnegative(value-24, f"signed determinant {r}")

    for d in (1, 2):
        f = division(d, x, y)[2]
        residue = triple(X(x), X(x+d), Y(x+y))-3*d*f
        require(not residue.coeff, f"polynomial identity at d={d}")
        g, r, _ = division(d, 4*(2+x)+y, 2+x)
        nonnegative(-r-5, "negative remainder")
        nonnegative(g+r-5, "right gap")
        f = division(d, x, 5+y)[2]
        nonnegative(f-2*x**3*(4*(5+y)-x)-5, "large offset")
        nonnegative(division(d, 1+x, -1-y)[1]-5, "positive remainder")
        for k, v in [(pivot(d, -4-x)+1+y, -4-x), (20+y, x-3)]:
            g, r, _ = division(d, k, v)
            nonnegative(g-r-5, "left gap")
        for v in (0, 1):
            nonnegative(-division(d, 20+x, v)[2]-5, "central offsets")
    return len(checks), 2, 16


def small_box():
    found = []
    for k in range(1, 20):
        for v in range(-3, 5):
            for d in (1, 2):
                f = division(d, k, v)[2]
                require(triple(X(k), X(k+d), Y(k+v)) == 3*d*f, "division mismatch")
                if k+v >= 2 and abs(f) <= 4:
                    found.append((k, v, d, f))
    require(found == [(1, 1, 1, -4)], "quadratic box")
    return found


def check_sources(paper, near, four):
    def code(row):
        return ",".join(map(str, row))
    nine_page = paper.split(r"\head{Theorem 38.}", 1)[1].split(r"\bottomrule", 1)[0]
    four_page = paper.split(r"\head{Theorem 40.}", 1)[1].split(r"\head{Proof.}", 1)[0]
    for base, text, section in [(MIXED + LEVEL, near, nine_page), (FOUR, four, four_page)]:
        for row in base:
            require("{"+code(row)+"}" in text, "Lean list discrepancy")
            require("("+code(row)+")" in section, "paper list discrepancy")
    require("2v^2+(3-2d)v+1-2d" in paper and "F=-4" in paper, "paper pivot")


def main():
    def read(f):
        return (ROOT / f).read_text(encoding="utf-8-sig")
    check_sources(read("notes/word-bases.tex"), read("lean/WordBases/NearLists.lean"),
                  read("lean/WordBases/SecondLists.lean"))
    a, b, c = sign_tests()
    print(f"{a} determinant inequalities, {b} polynomial identities, {c} pivot inequalities")
    print("304 inputs, surviving (k,v,d,F):", small_box())
    for h in range(2, 11):
        catalogue(h)
    print("B columns at h=2..10: arbitrary third word through h+5, both weights, 5+4 sets")
    print("Cumulative totals 0, 6, 8, 9. All equal triples through h+2: exactly 4.")
    print("The unbounded claims use Lean and the proofs in the paper.")


if __name__ == "__main__":
    main()
