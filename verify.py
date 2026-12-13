"""Independent checks for notation, orientation and the interpolation system.

Python 3.10+ with the standard library. No networking. The Lean proofs do
not depend on this script or on data from the OEIS.
"""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import permutations
from math import comb, factorial
from pathlib import Path


def check(actual, expected, label):
    if actual != expected:
        raise AssertionError(f"{label}: got {actual}, expected {expected}")


@cache
def table(n, z=1):
    """A357990, using only the leading digit and gap definition."""
    if not n:
        return 1
    low = n ^ (1 << (n.bit_length() - 1))
    run = n.bit_length() - low.bit_length()
    return (z + 1) ** run * table(low, z + 1) - z**run * table(low, z)


@cache
def product(n):
    return (1 + n.bit_count()) * product(n >> 1) if n else 1


@cache
def digits(n):
    """Column recurrence evaluated from left to right."""
    if not n:
        return (1,)
    prev = digits(n >> 1)
    old = prev + (0,)
    odd = (prev[0],) + tuple(old[k - 1] + (k + 1) * old[k] for k in range(1, len(old)))
    return odd if n & 1 else tuple(k * odd[k] for k in range(1, len(odd)))


def enumerate_perms(max_size):
    total = 0
    for size in range(1, max_size + 1):
        w = size - 1
        hist = [0] * (1 << w)
        # Original one-based positions. The last position cannot be an excedance.
        for p in permutations(range(1, size + 1)):
            mask = 0
            for pos, image in enumerate(p, 1):
                if image > pos:
                    mask |= 1 << (size - pos - 1)
            hist[mask] += 1
        check(sum(hist), factorial(size), ("total", size))
        total += sum(hist)
        for n, count in enumerate(hist):
            check(count, table(n), ("difference table", size, n))
            check(count, digits(n)[0], ("digit rule", size, n))
        # Count the masks allowed by each n, using the subset zeta transform.
        for i in range(w):
            for n in range(1 << w):
                if n & (1 << i):
                    hist[n] += hist[n ^ (1 << i)]
        for n, count in enumerate(hist):
            check(count, product(n), ("permitted", size, n))
    print(f"OK  {total:,} permutations on 1 through {max_size} symbols, including padded words")


@cache
def signed(n, k):
    if k == 0 or k > n:
        return int(n == k)
    return signed(n - 1, k - 1) - (n - 1) * signed(n - 1, k)


def gaussian(k):
    """Solve the stated system over Q without the proposed coefficients."""
    a = [[Fraction(table(((1 << i) - 1) << j)) for j in range(k + 1)]
         for i in range(1, k + 1)]
    for j in range(k):
        pivot = next(i for i in range(j, k) if a[i][j])
        a[j], a[pivot] = a[pivot], a[j]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(k):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [v[-1] for v in a]


def interpolation(top):
    for k in range(top + 1):
        r = gaussian(k)
        check(r, [-signed(k + 2, j + 2) for j in range(k)], ("weights", k))

        def residual(n):
            return table((2*n+1) << k) - sum(v * table((2*n+1) << j) for j, v in enumerate(r))

        den = residual((1 << k) - 1)
        check(den, factorial(k + 1)**2, ("pivot", k))
        for n in list(range(256)) + [(1 << i) - 1 for i in range(top + 2)]:
            row = digits(n)
            check(Fraction(residual(n), den), row[k] if k < len(row) else 0, ("entry", n, k))
    print(f"OK  exact Gaussian elimination and rational normalization for k = 0..{top}")


def transforms(bound):
    for n in range(bound):
        chosen = [k for k in range(n+1) if comb(n, k) % 2]
        check(sum(table(k) for k in chosen), product(n), ("forward", n))
        check(sum((-1)**(n.bit_count()-k.bit_count()) * product(k) for k in chosen),
              table(n), ("inverse", n))
    print(f"OK  two binomial transforms by direct binomial coefficients for n < {bound}")


def zero_bits(bound):
    for n in range(1, bound):
        w = n.bit_length() - 1
        x = n - (1 << w)
        holes = [i for i in range(w) if n & (1 << i) == 0]
        check((1 + len(holes)) * table(x) + sum(table(x + (1 << i)) for i in holes),
              table(n), ("zero positions", n))
        check(digits(n)[-1] * factorial(n.bit_count() + 1), product(n), ("last", n))
    print(f"OK  zero-position recurrence and factorial edge for 1 <= n < {bound}")


def at(p, j):
    return p[j] if 0 <= j < len(p) else 0


@cache
def poly(n, k=1):
    """Ascending coefficients of U(n,k), built by polynomial operations."""
    if n == 0:
        p = [1]
        for j in range(k):
            p = [j * at(p, i) + at(p, i-1) for i in range(len(p) + 1)]
        return tuple(p)
    prev = poly(n >> 1, k)
    if n & 1:
        return (0,) + prev
    # x(P(x+1) - P(x)), with the leading terms cancelled.
    return (0,) + tuple(sum(comb(i, j) * prev[i] for i in range(j + 1, len(prev)))
                        for j in range(len(prev) - 1))


@cache
def d(n, k, i):
    if i <= 0:
        return 0
    if not n:
        return abs(signed(k, k + 1 - i)) if i <= k else 0
    t = n ^ (1 << (n.bit_length() - 1))
    g = n.bit_length() - t.bit_length() - 1
    return (k + 1)**g * d(t, k + 1, i) - k**(g + 1) * d(t, k, i - 1)


@cache
def e(n, k, q):
    if q < 1 or q > n:
        return 0
    if n == 1:
        return poly(2*k)[k.bit_count() + 1]
    forced = at(poly(2*k), k.bit_count() - n + q + 1) if n-q <= k.bit_count() else 0
    return e(n-1, k, q) + e(n-1, k, q-1) + forced


def formula5(n, k, m, q):
    first = ((n+1) & -(n+1)).bit_length()
    top = n.bit_count() + k
    left = sum(d(n, k, top + 1 - i) * table((((1 << (i-1))-1) << m) + q)
               for i in range(first, top + 1))
    right = factorial(k) * table((n << m) + q, k)
    return left, right


def polynomials():
    count = 0
    for n in range(256):
        for k in range(1, 7):
            p = poly(n, k)
            check(sum(p), factorial(k) * table(n, k), ("at one", n, k))
            for j in range(1, n.bit_count() + k + 2):
                check(at(p, j), d(n, k, n.bit_count()+k+1-j), ("reversed", n, k, j))
        for m in range(8):
            target = poly((2*n + 1) * 2**(m+1) - 2)
            for q in range(len(target)+2):
                check(at(target, q), e(m+n.bit_count()+1, n, q), ("Conjecture 9", m, n, q))
        if n < 64:
            for k in range(1, 7):
                for m in range(6):
                    for q in range(1 << m):
                        left, right = formula5(n, k, m, q)
                        deficit = n.bit_length() + m - ((n << m) + q).bit_length()
                        check(left, k**deficit * right, ("padding law", n, k, m, q))
                        check(left == right, n > 0 or k == 1 or q.bit_length() == m,
                              ("classification", n, k, m, q))
                        count += 1
    check(formula5(0, 2, 1, 0), (4, 2), "small witness")
    for k in range(1, 19):
        check(formula5(0, k, 1, 0), (k*factorial(k), factorial(k)), ("empty", k))
        check(formula5(2, k, 0, 1), ((3*k*(k+1)+1)*factorial(k), factorial(k)), ("carry", k))
    print(f"OK  A373183, reversed coefficients, Conjecture 9, {count:,} suffix cases and two families")


def compare_tables(folder):
    files = {
        "284005": (8192, "406af5ede5e15e98800901fed2c95d158f0b3413a9aae5a222336b5fd798b0ea", product),
        "329369": (8192, "c5f756627e5bdad5cdf8ff75e3dfc4558ad63d068358a36534eafb3173910b5d", table),
        "341392": (16385, "7ad2487eb7f2befd2000c6a4b3d20c9a16e3b415ed32f1257dab4bfc0c6b378b",
                   lambda n: digits(n)[-1]),
    }
    for seq, (length, digest, formula) in files.items():
        raw = (folder / f"b{seq}.txt").read_bytes()
        check(sha256(raw).hexdigest(), digest, f"OEIS {seq} SHA256")
        pairs = [tuple(map(int, line.split())) for line in raw.splitlines()
                 if line.strip() and not line.startswith(b"#")]
        check(len(pairs), length, seq)
        for n, pair in enumerate(pairs):
            check(pair, (n, formula(n)), (seq, n))
            if seq == "329369":
                check(pair[1], digits(n)[0], ("independent digit rule", n))
        print(f"OK  OEIS A{seq}, {length:,} terms")
    for seq in ["357990", "379817", "373183"]:
        p = folder / f"A{seq}.seq"
        if not p.is_file():
            continue
        data = [int(x) for line in p.read_text(encoding="utf-8").splitlines()
                if line[:2] in ("%S", "%T", "%U") for x in line.split()[2].split(",") if x]
        if seq == "357990":
            values = (table(d-z, z) for d in range(1, len(data)+1) for z in range(1, d+1))
        elif seq == "373183":
            values = (v for n in range(len(data)) for v in poly(n)[1:])
        else:
            values = (v for n in range(len(data)) for v in digits(n))
        check([next(values) for _ in data], data, seq)
        print(f"OK  OEIS A{seq}, {len(data)} flattened terms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path, help="Optional directory of reference tables")
    args = parser.parse_args()
    enumerate_perms(10)
    transforms(512)
    zero_bits(1 << 14)
    interpolation(12)
    polynomials()
    if args.tables:
        compare_tables(args.tables)
