"""Independent exact checks for the transfer matrices and spacing rates.

Python 3.10+. Checks all nonempty fibers through length seven, forced
boundary constructions and rational brackets for the phases. Tables are
read-only by default. Use --write to regenerate them. No eigenvalue solver.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import argparse
import csv
import io

import marked


OUT = Path(__file__).resolve().parents[1] / 'evidence'
SCALE = 10**12
WEIGHTS = [(1, 10), (1, 5), (1, 4), (3, 10), (2, 5), (9, 20), (1, 2),
           (11, 20), (3, 5), (13, 20), (2, 3), (69, 100), (6978, 10000),
           (6979, 10000), (7, 10), (4, 5), (6, 7), (1, 1), (3, 2), (2, 1)]


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def allowed(i, a, x):
    return x == 0 or a <= i < a+x


def transfer(w, boundary=False):
    """Track the first endpoint only. The prefix sum recovers the other."""
    n, total = len(w), 0
    states = {0: Counter({0: 1})}
    for i, digit in enumerate(w):
        if not digit:
            continue
        out = defaultdict(Counter)
        for a, h in states.items():
            b = total-a
            for x in range(max(0, b+digit-n), min(digit, n-a)+1):
                y = digit-x
                if boundary and i in (0, n-1) and (x == 0 or y == 0):
                    continue
                if allowed(i, a, x) and allowed(i, b, y):
                    step = 1+int(x > 0 and y > 0)
                    for degree, count in h.items():
                        out[a+x][degree+step] += count
        states = out
        total += digit
    return states.get(n, Counter()) if total == 2*n else Counter()


def block(w, left):
    """Compare legal moves and the claimed matrix on all nonzero entries."""
    right = w-left
    # Translate the site to 0. The two old endpoints are p+1-left and -p.
    entries = {}
    for p in range(min(-right, 0)-1, max(left, w)+1):
        for x in range(w+1):
            if allowed(0, p+1-left, x) and allowed(0, -p, w-x):
                entries[p, p+x] = 1+int(0 < x < w)
    model = {(p, p): 1 for p in range(w)}
    model.update({(p, p+w): 1 for p in range(-right, left)})
    model.update({(p, q): 2 for p in range(left) for q in range(left, w)})
    require(entries == model, ('support', w, left))
    if left <= 0 or right <= 0:
        norm_row = max(Counter(p for p, q in entries).values())
        norm_col = max(Counter(q for p, q in entries).values())
        require(norm_row*norm_col <= 2, 'one-sided norm')
    else:
        require(len(entries) == 2*w+left*right, 'block size')


def target(k, m):
    """m interior spots. The first and last sites are also occupied."""
    return (k+1,) + ((0,)*(k-1)+(2*k,))*m + (0,)*(k-1) + (k+1,)


def lower(k, m):
    """First and last moves double. Interior pieces have size one or two."""
    return Counter({4+2*(m-j): k*comb(m-j, j)*k**(m-2*j)*2**j
                    for j in range(m//2+1)})


def polynomial(a, b, k, p, q=SCALE):
    """Sign of x^(2k)-k*z^2*x^k-2*z^2, for z=a/b and x=p/q."""
    u, v = p**k, q**k
    return b*b*u*u - a*a*v*(k*u+2*v)


def bisect(lo, hi, left):
    require(left(lo) and not left(hi), 'initial bracket')
    while lo+1 < hi:
        mid = (lo+hi)//2
        if left(mid):
            lo = mid
        else:
            hi = mid
    return lo


def bracket(a, b, k):
    return bisect(0, SCALE*(3+(a*a)//(b*b)), lambda p: polynomial(a, b, k, p) <= 0)


def locate(a, b):
    """A bracket separating the maximum from both adjacent competitors."""
    def rising(k):
        return bracket(a, b, k) < bracket(a, b, k+1)
    end = 1
    while rising(end):
        end *= 2
    k = bisect(0, end, lambda j: j == 0 or rising(j))+1
    p = bracket(a, b, k)
    require(p > SCALE, 'positive growth')
    require(polynomial(a, b, k, p) <= 0 < polynomial(a, b, k, p+1), 'root')
    for j in (k-1, k+1):
        if j > 0:
            require(polynomial(a, b, j, p) > 0, 'overlapping brackets')
    # B(t) is the larger root of X^2-(2+t)X+1. Avoid rounding its value.
    x = p+1
    require(b*b*(x*x+SCALE*SCALE) < (2*b*b+a*a)*SCALE*x, 'strict gain')
    return a, b, k, p, p+1


def crossing(k):
    """Enclose the crossing rate x and recover z from t=x^(2k)/(k*x^k+2)."""
    q = 10**21

    def left(p):
        return p**(k+1)*((k+1)*q-k*p) > 2*(p*p-q*q)*q**k

    def weight(p):
        u, v = p**k, q**k
        return isqrt((SCALE*u)**2//(v*(k*u+2*v)))

    lo = bisect(q, 2*q, left)
    a, b = weight(lo), weight(lo+1)+1
    x, y = lo//(q//SCALE), (lo+1)//(q//SCALE)+1
    require(b == a+1 and y == x+1, 'precision')
    return k, k+1, a, b, x, y


def verify(rates, crosses):
    require([r[:2] for r in rates] == WEIGHTS, 'weight list')
    require(all(p[2] > q[3] for p, q in zip(crosses, crosses[1:])), 'phase ordering')
    require([r[2] for r in rates if r[0] in (6978, 6979)] == [2, 1], 'first crossing')
    count = 0
    for w in range(1, 25):
        for left in range(-w, 2*w+1):
            block(w, left)
            count += 1
    print(f'OK  {count} translated one-site matrices, all entries, including degenerate cases.')
    for k in range(1, 13):
        for m in range(10):
            w = target(k, m)
            require(len(w) == 1+(m+1)*k and sum(w) == 2*len(w), 'periodic geometry')
            require(transfer(w, True) == lower(k, m), ('fixed ends', k, m))
    print('OK  120 periodic lower constructions with both end moves double, lengths up to 121.')
    targets = pairs = 0
    for n in range(8):
        size, data = marked.census(n)
        targets += len(data)
        pairs += size**2
        profiles = set()
        for w, h in data.items():
            require(transfer(w) == h, ('full transfer', w))
            profiles.add(tuple(sorted(h.items())))
        for a, b, k, lo, hi in rates:
            for h in profiles:
                mass = marked.scaled(dict(h), n, a, b)
                require(mass*SCALE**n <= hi**n*b**(2*n), ('finite bound', n, a, b, k))
    print(f'OK  Transfer versus {pairs} ordered pairs and {targets} targets through length 7.')
    print(f'OK  {len(rates)} rational weights and {len(crosses)} adjacent phase changes, scale {SCALE}.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    rates = [locate(a, b) for a, b in WEIGHTS]
    crosses = [crossing(k) for k in range(1, 33)]
    verify(rates, crosses)
    for name, columns, table in [
        ('spacing-rates', 'a,b,gap,rate_lower,rate_upper', rates),
        ('spacing-crossings', 'gap,next,weight_lower,weight_upper,rate_lower,rate_upper', crosses)
    ]:
        p = OUT / (name+'.csv')
        out = io.StringIO()
        out.write(columns+'\n')
        csv.writer(out, lineterminator='\n').writerows(table)
        blob = out.getvalue().encode('ascii')
        if args.write:
            p.write_bytes(blob)
        require(p.read_bytes().replace(b'\r\n', b'\n') == blob, name)


if __name__ == '__main__':
    main()
