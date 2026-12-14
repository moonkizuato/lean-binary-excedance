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


@cache
def second(n, k):
    """Stirling numbers of the second kind, with zero extension."""
    if k == 0 or k > n or k < 0:
        return int(n == k)
    return k * second(n-1, k) + second(n-1, k-1)


@cache
def extended(n, i):
    """A358612 from the original division recurrence."""
    if i < 1:
        return 0
    if not n:
        return int(i <= 2)
    if i == 1:
        return 1
    h = n >> 1
    total = i * extended(h, i) + extended(h, i-1)
    if n & 1:
        return total
    quotient, remainder = divmod(extended(n, i-1) + extended(h, i-1), i-1)
    check(remainder, 0, ("exact division", n, i))
    return total - quotient


def stirling_rows(bound):
    for k in range(bound):
        w = k.bit_count()
        check(extended(k, w+2), digits(k)[-1], ("last A358612", k))
        check(extended(k, w+3), 0, ("truncation A358612", k))
        if k:
            g = (k & -k).bit_length()-1
            h = k >> (g+1)
            for j in range(2, w+4):
                check(extended(k, j), (j-1)**g * extended(h, j-1) + j**(g+1)*extended(h, j),
                      ("odd core", k, j))
        for q in range(1, w+4):
            rev = sum(signed(w-i+3, q+1) * extended(k, w-i+3)
                      for i in range(1, w-q+4))
            check(at(poly(k), q), (-1)**(w+q+1) * rev, ("A373183 (7)", k, q))
        for m in range(8):
            n = (2*k+1) << m
            total = sum(factorial(i) * i**m * extended(k, i) * (-1)**(w+2-i)
                        for i in range(1, w+3))
            check(total, table(n), ("A329369 (4)", k, m))
            for q in range(1, w+4):
                val = sum(signed(i, q) * extended(k, i) * i**m for i in range(q, w+3))
                check(at(poly(n), q), (-1)**(w+q) * val, ("A373183 (8)", k, m, q))
    print(f"OK  A358612 and both signed coefficient identities for k < {bound}")


@cache
def mo_count(n):
    """The recurrences stated in MathOverflow 434911."""
    if not n:
        return 1
    k = n >> 1
    if n & 1:
        return mo_count(k)
    bit = k & -k
    return mo_count(k) + mo_count(k-bit) + mo_count(2*k-bit)


def simpler(n, p, i):
    lost = sum(comb(p, j)*second(n-p+j, i-1) for j in range(p+1))
    return second(n+1, i) - lost


def gap_recurrence(top):
    count = 0
    for n in range(1, top+1):
        for p in range(n):
            for m in range(6):
                val = sum((-1)**(n-i) * factorial(i)*i**m * simpler(n, p, i)
                          for i in range(1, n+1))
                x = (2**n-2**p-1) << m
                check(val, table(x), ("simplified one-hole formula", n, m, p))
                if n <= 12:
                    check(val, mo_count(x), ("original recurrence", n, m, p))
                count += 1
    check([simpler(5, 3, i) for i in range(1, 6)], [1, 23, 44, 19, 2], "worked example")
    print(f"OK  {count:,} simplified sums for n = 1..{top}, including both endpoints")


def one_hole(top):
    """Use the printed expression, including the factor p-j-1."""
    for n in range(2, top+1):
        for p in range(1, n):
            coeffs = []
            for i in range(1, n+1):
                value = (i-p+1)*second(n, i) - second(n-p, i-p)
                for j in range(p-1):
                    inner = sum((i-k)**p * comb(j, k) * (-1)**k for k in range(j+1))
                    value += Fraction((p-j-1)*second(n-p, i-j)*inner, factorial(j))
                check(value, simpler(n, p, i), ("coefficient identity", n, p, i))
                coeffs.append(value)
            for m in range(6):
                total = sum(factorial(i)*i**m*(-1)**(n-i)*v for i, v in enumerate(coeffs, 1))
                check(total, table((2**n-2**p-1) << m), ("A329369 (5)", n, m, p))
    print(f"OK  A329369 (5), n = 2..{top}, including deletion of the leading bit")


@cache
def level(n, k, m):
    """W with zero on the right diagonal of every positive row."""
    if k < 0 or k > n or m <= 0:
        return 0
    if n == 0:
        return 1
    if k == n:
        return 0
    return ((k+m)*level(n-1, k, m) + (n-k)*level(n-1, k-1, m)
            + level(n, k, m-1))


def blocks(bound):
    for n in range(1, bound):
        bit = n & -n
        for q in range(1, n.bit_count()+2):
            check(at(poly(2*n), q), at(poly(n), q)+at(poly(n-bit), q)+at(poly(2*n-bit), q),
                  ("A373183 (1)", n, q))
        word = bin(n)[2:]
        if "0" not in word:
            check(poly(n), (0,)*len(word)+(0, 1), ("all ones", n))
            continue
        s = word.index("0")
        suffix = word[s:].lstrip("0")
        g = len(word)-s-len(suffix)
        t = int(suffix or "0", 2)
        indices = [((2**j-1) << len(suffix))+t for j in range(s+1)]
        for q in range(1, n.bit_count()+3):
            p = [sum(at(poly(indices[j]), q)*level(s-j, k-j, j+1)
                     for j in range(k+1)) for k in range(s)] + [at(poly(indices[s]), q)]
            value = sum(p[s-i] * sum((s-j+1)**g * comb(i, j) * (-1)**j
                                      for j in range(i+1)) for i in range(s+1))
            check(value, at(poly(n), q), ("A373183 (3)", n, q))
    for m in range(9):
        for n in range(9):
            for k in range(32):
                total = sum(comb(m-i, j) * (m-j+1)**n * table(k << (q+1))
                            * level(m-q, i-q, q+1) * (-1)**j
                            for i in range(m+1) for j in range(m-i+1) for q in range(i+1))
                check(total, table((((2*k+1) << n)-1) << m), ("A329369 (8)", m, n, k))
    print(f"OK  leading blocks at n < {bound}, 2,592 trailing-block sums")


@cache
def marked(n, j):
    """Sparse polynomial in the original, unreversed b recurrence."""
    if j == 0:
        return {n: digits(n)[-1]}
    if n == 0:
        return {}
    h = n >> 1
    if n & 1:
        out = marked(h, j).copy()
        for e, v in marked(h, j-1).items():
            out[e] = out.get(e, 0) + (h.bit_count()-j+2)*v
    else:
        out = {e: (h.bit_count()-j+1)*v for e, v in marked(n+1, j).items()}
    return {e: v for e, v in out.items() if v}


@cache
def coefficient_list(n):
    if n == 0:
        return (1,)
    m = n ^ (1 << (n.bit_length()-1))
    smaller = coefficient_list(m)
    gap = n.bit_length()-1-m.bit_length()
    factor = Fraction(1)
    result = []
    for k in range(n.bit_length()-n.bit_count()+1):
        if k:
            factor *= 1 + Fraction(1, (n >> (n.bit_length()-k)).bit_count())
        result.append(factor * sum(smaller[max(0, k-gap):]))
    return tuple(result)


def prefix_tags(bound):
    for n in range(bound):
        tags = marked(n, n.bit_count())
        values = coefficient_list(n)
        check(sorted(tags.items()), [(n >> (n.bit_length()-k), v)
                                     for k, v in enumerate(values)], ("A329369 (10)", n))
        check(sum(tags.values()), table(n), ("coefficient total", n))
    check(marked(12, 2), {0: 7, 1: 12, 3: 12}, "missing exponent at n=12")
    print(f"OK  polynomial supports, nonzero coefficients and totals for n < {bound}")


def compressed_and_eulerian(top):
    for w in range(top+1):
        hist = [0]*(w+1)
        for n in range(1 << w):
            hist[n.bit_count()] += table(n)
        check(hist, [level(w+1, k, 1) for k in range(w+1)], ("Eulerian", w))
    for n in range(1, 1024):
        ones = [i for i in range(n.bit_length()) if n & (1 << i)]
        gaps = [a-b for a, b in zip(ones, [-1]+ones)]
        total = 0
        for j in range(1 << len(ones)):
            v = (-1)**(len(ones)-j.bit_count())
            for i, g in enumerate(gaps):
                v *= (1+(j >> i).bit_count())**g
            total += v
        check(total, table(n), ("compressed inverse", n))
    print(f"OK  compressed transform through 1023 and Eulerian histograms through width {top}")


def rook_tours(top):
    total = 0
    for size in range(1, top+1):
        counts = [0]*(1 << (size-1))
        for order in permutations(range(size)):
            # Assign black to each departure cell followed by a smaller label.
            # The final cell and all remaining departure cells must be white.
            black = sum(1 << a for a, b in zip(order, order[1:]) if b < a)
            counts[black >> 1] += 1
        for mask, count in enumerate(counts):
            check(count, table(mask), ("rook order", size, mask))
        total += sum(counts)
    print(f"OK  {total:,} complete rook visit orders on 1 through {top} cells")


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
    level_tables = {"173018": 1, "062253": 2, "062254": 3, "062255": 4}
    for seq in ["357990", "379817", "373183", "358612", "008292", *level_tables]:
        p = folder / f"A{seq}.seq"
        if not p.is_file():
            continue
        data = [int(x) for line in p.read_text(encoding="utf-8").splitlines()
                if line[:2] in ("%S", "%T", "%U") for x in line.split()[2].split(",") if x]
        if seq == "357990":
            values = (table(d-z, z) for d in range(1, len(data)+1) for z in range(1, d+1))
        elif seq in level_tables:
            values = (level(n, i, level_tables[seq]) for n in range(len(data))
                      for i in range(n+1))
        elif seq == "008292":
            values = (level(n, i, 1) for n in range(1, len(data)+1) for i in range(n))
        elif seq == "358612":
            values = (extended(n, i) for n in range(len(data)) for i in range(1, n.bit_count()+3))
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
    stirling_rows(1024)
    one_hole(18)
    gap_recurrence(18)
    blocks(4096)
    prefix_tags(4096)
    compressed_and_eulerian(13)
    rook_tours(9)
    if args.tables:
        compare_tables(args.tables)
