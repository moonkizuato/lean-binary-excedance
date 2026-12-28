"""Independent integer verification of Theorem 26D.

Use matrix products and the four corners of a rectangle for the fixed row.
The Lean proof uses a linear minimum, with all exclusions in the kernel.
"""
from ast import literal_eval
from math import comb, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IDENTITY = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
SEED = (3, 3, 1)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matrix(k):
    return ((k+1, 0, 0), (comb(k+1, 2), k, 0),
            (comb(k+1, 3), comb(k, 2), k-1))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def apply(M, v):
    return tuple(dot(r, v) for r in M)


def multiply(A, B):
    columns = tuple(zip(*B, strict=True))
    return tuple(tuple(dot(r, c) for c in columns) for r in A)


def cross(x, y):
    return tuple(x[i]*y[j] - x[j]*y[i] for i, j in [(1, 2), (2, 0), (0, 1)])


def trace(ks):
    x, w = (0, 1, 1), (2, 3, 2)
    for k in ks:
        x, w = apply(matrix(k), x), apply(matrix(k), w)
    return x, w


def admissible(x, w):
    divisor = gcd(*cross(x, w))
    require(divisor > 0, "dependent rows")
    return x[1] % 3 != 0 and all((a+b) % divisor == 0 for a, b in zip(x, w, strict=True))


def candidates():
    table, tested = {}, 0
    pending = [()]
    while pending:
        ks = pending.pop()
        for k in range(ks[-1] if ks else 7, 28):
            if (not ks and k % 12 != 7) or k % 3 == 0:
                continue
            child = ks + (k,)
            tested += 1
            x, w = trace(child)
            if admissible(x, w):
                require(len(child) <= 3, "unexpected fourth step after 110")
                table[child] = (x, w)
                pending.append(child)
    return table, tested


def corners(k):
    B = comb(k+1, 2)
    C = comb(k+1, 3) + comb(k, 2)*B
    return ((1, b, c) for b in (1, B) for c in (0, C))


def high(p):
    a, b, c = p
    return c > 0 and 2*b + 64*c >= 0 and 6*a + 195*b + 4160*c > 0


def inspect(x, w, M):
    _, u, p = x
    v, b, c = w
    F, G = (p*b-u*c, -p*v, u*v), (u+b, -v, 0)
    for t in range(-M, M+1):
        if (1-p*t) % u == 0:
            n = (1-p*t)//u
            require((-1-b*n-c*t) % v != 0, "small normal parameter")
    tests = [tuple(M*f+sign*g for f, g in zip(F, G, strict=True)) for sign in (-1, 1)]
    require(all(map(high, tests)), "unbounded final height")
    nodes = seeds = maximum = 0
    stack = [(IDENTITY, 64, 0)]
    while stack:
        product, h, depth = stack.pop()
        nodes += 1
        maximum = max(maximum, depth)
        require(depth < 64, "depth exceeded")
        points = [apply(product, r) for r in corners(h)]
        values = [dot(q, point) for q in tests for point in points]
        if min(values) > 0 or max(values) < 0:
            continue
        seeds += 1
        y = apply(product, SEED)
        f, g = dot(F, y), dot(G, y)
        require(M*abs(f) > abs(g) or (f != 0 and g % f != 0), "unresolved seed")
        for j in range(2, h+1):
            if j % 6 in (0, 2):
                stack.append((multiply(product, matrix(j)), j, depth+1))
    return nodes, seeds, maximum


def results():
    table, tested = candidates()
    path = ROOT / "lean/WordBases/OddHeights.lean"
    text = path.read_text(encoding="utf-8-sig")
    entries = literal_eval(text.split("def traces : List (List ℕ) :=", 1)[1].split("def passes", 1)[0].strip())
    require([list(a) for a in sorted(table)] == entries, "different Lean height lists")
    require(len(table) == 10, "different number of prefixes")
    rows = []
    for ks, (x, w) in sorted(table.items()):
        M = 16 if ks == (7,) else 144
        rows.append((ks, M, *inspect(x, w, M)))
    return rows, tested


def check_paper(rows, paper):
    block = paper.split("Depth"+r"\\", 1)[1].split(r"\bottomrule", 1)[0]
    for ks, M, nodes, seeds, depth in rows:
        label = ",".join(map(str, ks))
        line = "$"+label+f"$ & {M} & {nodes} & {seeds} & {depth}" + r"\\"
        require(line in block, f"paper trace {label}")


def main():
    rows, tested = results()
    check_paper(rows, (ROOT / "notes/word-bases.tex").read_text(encoding="utf-8-sig"))
    print(f"{tested} prefix extensions, {tested-len(rows)} excluded by divisibility")
    print("heights after 110 | threshold | nodes | seed tests | maximum depth")
    for ks, M, nodes, seeds, depth in rows:
        print(",".join(map(str, ks)), M, nodes, seeds, depth, sep=" | ")
    print("Total nodes:", sum(row[2] for row in rows))
    print("Ten cases excluded. A second pair requires a zero at height at least 28.")


if __name__ == "__main__":
    main()
