"""Cubic support-switch bounds, integer brackets and a sparse transfer audit.

The threshold test is sufficient. A zero verdict says that the estimates
do not decide this comparison. It is never a certificate of a tie.
The transfer calculation evaluates a single proposed sum vector directly.
It does not infer optimality from the number of its nonzero sites.
"""
import argparse
import csv
from fractions import Fraction as Q
from functools import lru_cache
from io import StringIO
from pathlib import Path
from random import Random

from marked import census


OUT = Path(__file__).resolve().parents[1] / 'evidence'
MAX_RANK = 4096
DEFAULT = 10**12 + 1
MAX_N = 10**200
LENGTHS = (2, 3, 8, 884736, 884737, 2097152, 2097153, 4096001,
           10**7, 10**8, 10**9, 10**10, 10**11, 995207675904,
           995207675905, DEFAULT, 1004807684096, 1004807684097,
           10**15 + 1, 10**18 + 1, 10**24 + 1, 10**36 + 1,
           10**60 + 1, 10**120 + 1)
RANKS = (1, 2, 3, 4, 5, 8, 10, 16, 25, 30, 31, 32, 50, 64, 100,
         125, 160, 200, 256, 300, 309, 310)


def check(p, label):
    if not p:
        raise ValueError(label)


def size(k):
    """First length meeting the cubic sufficient condition at rank k."""
    check(k >= 1, 'positive rank')
    return (32*(k+2))**3 + 1


def cube_root(m):
    """Integer Newton iteration from above. Independent of the Lean recursion."""
    check(m >= 0, 'nonnegative radicand')
    if m == 0:
        return 0
    t = 1 << ((m.bit_length()+2)//3)
    while True:
        v = (2*t + m//(t*t))//3
        if v >= t:
            check(t**3 <= m < (t+1)**3, 'cube bounds')
            return t
        t = v


def guaranteed(n):
    check(n >= 2, 'length at least two')
    return max(0, cube_root(n-1)//32 - 2)


@lru_cache(maxsize=128)
def quotient(r):
    """Return a numerator and denominator for gamma_r when r >= 2."""
    check(2 <= r <= MAX_RANK, 'rational junction range')
    return (r+1)**(r+1), r**r


def gap(a, b, r):
    """Sign of a/b - gamma_r, allowing negative a. No radical evaluation."""
    check(1 <= r <= MAX_RANK and b > 0, 'comparison input')
    if r == 1:
        return -1 if a <= 2*b else (a-2*b)**2 - 12*b*b
    p, q = quotient(r)
    return a*q - b*p


def side(n, r, a, b):
    """-1 certifies z < tau_r, +1 certifies tau_r < z, 0 is unresolved."""
    check(0 < r <= MAX_RANK and n >= size(r), 'rank outside guarantee')
    check(a >= 0 and b > 0, 'nonnegative test weight')
    x, d, e = (n-1)*a*a, b*b, 51*(r+2)*a*b
    if gap(2*x+d, 2*d, r) <= 0 or gap(x+e, d, r) < 0:
        return -1
    if gap(2*x-d, 2*d, r) >= 0 or gap(x-e, d, r) > 0:
        return 1
    return 0


def bracket(n, r, digits=None):
    """Closest certified grid points adjacent to the unresolved interval."""
    if digits is None:
        digits = len(str(n)) + 3
    check(1 <= digits <= 240, 'decimal places')
    base = 10**digits

    def boundary(threshold):
        lo, hi = 0, base
        check(side(n, r, lo, base) < threshold <= side(n, r, hi, base),
              'grid endpoints')
        while hi-lo > 1:
            m = (lo+hi)//2
            if side(n, r, m, base) >= threshold:
                hi = m
            else:
                lo = m
        return hi
    low, high = boundary(0)-1, boundary(1)
    check(0 <= low < high <= base, 'grid order')
    check(side(n, r, low, base) == -1 and side(n, r, low+1, base) >= 0
          and side(n, r, high-1, base) <= 0 and side(n, r, high, base) == 1,
          'grid adjacency')
    return low, high, base


def count_range(n, z, limit=MAX_RANK):
    """Bounds on every winning support, optionally using the final plateau."""
    check(z > 0 and 1 <= limit <= MAX_RANK, 'weight and limit')
    k = min(guaranteed(n), limit)
    if k == 0:
        return 2, n
    a, b = z.numerator, z.denominator

    def last(needed):
        lo, hi = 0, k+1
        while hi-lo > 1:
            m = (lo+hi)//2
            if side(n, m, a, b) >= needed:
                lo = m
            else:
                hi = m
        return lo
    lower, through = last(1), last(0)
    check(lower <= through, 'support order')
    upper = through+2 if through < k else n
    x, d = (n-1)*a*a, b*b
    if lower == k and gap(2*x-d, 2*d, k) >= 0 and gap(4*x-3*d, 4*d, k) <= 0:
        upper = k+2
    return lower+2, upper


def row(n):
    k = guaranteed(n)
    check((k == 0 or size(k) <= n) and n < size(k+1), 'guarantee inverse')
    return n, cube_root(n-1), k, (size(k) if k else ''), size(k+1)


def transfer(n, sites, a, b, lift=1):
    """Return b^(2s) lift^(2s) F(v,a/(b lift)) and largest interval count.

    The input lists the s strictly increasing nonzero positions and values.
    After a prefix of total weight S, the row endpoints are p and S-p.
    Store an integer density on disjoint inclusive intervals of p. Two
    writes forget p. A single write translates one clipped interval.
    """
    check(n >= 1 and a > 0 and b > 0 and lift in (1, 2), 'transfer parameters')
    total, last, bands, peak = 0, -1, [(0, 0, 1)], 1
    for i, w in sites:
        check(last < i < n and w > 0, 'sites in increasing order')
        last = i
        new = total+w
        diff = {}

        def add(lo, hi, amount):
            lo, hi = max(lo, new-n, 0), min(hi, n, new)
            if lo <= hi and amount:
                diff[lo] = diff.get(lo, 0)+amount
                diff[hi+1] = diff.get(hi+1, 0)-amount

        both = 0
        for lo, hi, mass in bands:
            both += max(0, min(hi, i)-max(lo, total-i)+1)*mass
            single = mass*a*b*lift
            add(max(lo+w, i+1), min(hi+w, i+w), single)
            add(max(lo, total-i), min(hi, total-i+w-1), single)
        add(i+1, new-i-1, both*a*a)
        bands = []
        left = active = 0
        for edge in sorted(diff):
            if not diff[edge]:
                continue
            if active and left < edge:
                bands.append((left, edge-1, active))
            active += diff[edge]
            check(active >= 0, 'unsigned band mass')
            left = edge
        check(active == 0, 'closed band')
        peak = max(peak, len(bands))
        total = new
    if total != 2*n:
        return 0, peak
    check(not bands or (len(bands) == 1 and bands[0][:2] == (n, n)), 'last diagonal')
    return (bands[0][2] if bands else 0), peak


def candidate(n, r):
    """Rounded test pattern from the envelope lower bound, without zeros."""
    check(r >= 2 and n > r*r, 'test pattern range')
    k = (n-1)//r+1
    d = n-1-(r-1)*k
    word = [(0, d), (d, d+k+1)]
    word.extend((d+j*k, 2*k) for j in range(1, r-1))
    word.append((n-1, k+1))
    check(sum(w for _, w in word) == 2*n and len(word) == r+1, 'pattern totals')
    return tuple(word)


def score(n, word, z, lift=1):
    a, b = z.numerator, z.denominator
    numerator, bands = transfer(n, word, a, b, lift)
    return Q(numerator, b**(2*len(word))), bands


def small_direct(last=8):
    """Compare interval transfer with the full enumeration of pointed parts."""
    pairs = fibers = trials = 0
    for n in range(1, last+1):
        m, spectra = census(n)
        pairs += m*m
        check(sum(sum(hist.values()) for hist in spectra.values()) == m*m,
              'ordered pairs')
        fibers += len(spectra)
        for word, hist in spectra.items():
            sites = [(i, w) for i, w in enumerate(word) if w]
            s = len(sites)
            for a, b, lift in ((2, 3, 1), (1, 128, 1), (1, 128, 2)):
                expected = sum(count*a**h*(b*lift)**(2*s-h)
                               for h, count in hist.items())
                got, _ = transfer(n, sites, a, b, lift)
                check(got == expected, ('direct', word, a, b, lift))
                trials += 1
    return pairs, fibers, trials


def approximate(x, digits=15):
    """Floor, never round, a nonnegative rational at a fixed number of places."""
    check(x >= 0, 'floor input')
    k = x.numerator*10**digits//x.denominator
    return f'{k//10**digits}.{k%10**digits:0{digits}d}'


def pattern_audit(n, r, z):
    """Evaluate a test vector at an exactly isolated rank. No search for a maximum."""
    check(count_range(n, z) == (r+1, r+1), 'rank not isolated')
    x = (n-1)*z*z
    check(128*z <= 1 and 32*(x+1)*z <= 1 and r <= x, 'window test')
    check(gap(x.numerator, x.denominator, r-1) > 0
          and gap(x.numerator, x.denominator, r) < 0, 'limiting rank')
    word = candidate(n, r)
    rev = tuple((n-1-i, w) for i, w in reversed(word))
    power = (x/r)**r
    full, bands = score(n, word, z)
    half, _ = score(n, word, z, 2)
    check(score(n, rev, z)[0] == full, 'reversal')
    check(score(n, word, z/2)[0]*4**len(word) == half, 'lift')
    check((power+z)*z*z <= full <= (1+17*z)*z*z*power, 'ordinary envelope')
    check(full <= half <= (1+77*z)*z*z*power < 2*full, 'half-weight test word')
    return (r, r+1, z.numerator, z.denominator, bands,
            approximate(full/(z*z*power)), approximate(half/full))


def certificate(n, r):
    """A rational bracket for the switch, and a safe sample below it."""
    left, right, base = bracket(n, r)
    check(count_range(n, Q(left, base)) == (r+1, r+1), 'left witness')
    if r == 1:
        return (r, left, right, base, 2, '', '', '', '', '')
    q = pattern_audit(n, r, Q(left, base))
    return (r, left, right, base, *q[1:])


def table(name, fields, rows, write):
    output = StringIO(newline='')
    writer = csv.writer(output, lineterminator='\n')
    writer.writerow(fields.split())
    writer.writerows(rows)
    data = output.getvalue().encode('ascii')
    path = OUT/name
    if write:
        path.write_bytes(data)
    check(path.read_bytes() == data, name)
    print('Checked', name, len(rows), 'rows')


def probes():
    rng = Random(310312)
    for i in range(1, 1025):
        k = i if i <= 512 else 1+rng.randrange(10**rng.randrange(1, 64))
        b = size(k)
        for j in (-1, 0, 1):
            check(guaranteed(b+j) == k-(j < 0), 'on either side of a cube')
    for _ in range(1024):
        row(rng.randrange(2, MAX_N))
    for k in range(1, 513):
        n = size(k)
        c = 3*(k+2)
        check(1156*c**3 < n-1 and c >= 8, 'cubic allowance')
        check(gap(2*c-3, 2, k) >= 0 and gap(c, 1, k+1) >= 0, 'junction cap')
        left, right, base = bracket(n, k)
        check(count_range(n, Q(left, base)) == (k+1, k+1), 'minimal length')
        if k >= 2:
            p, q = quotient(k)
            u, v = quotient(k+1)
            check(2*(k+1)*q <= p <= 3*(k+1)*q and p*v+2*v*q <= q*u,
                  'uniform spacing')
            s = (n-1)*left**2
            check((2*s+base**2)*q <= 2*base**2*p
                  or (s+51*(k+2)*left*base)*q < base**2*p, 'left rational')
            s = (n-1)*right**2
            check((2*s-base**2)*q >= 2*base**2*p
                  or (s-51*(k+2)*right*base)*q > base**2*p, 'right rational')
    print('Inverse probes', 4096)
    print('Minimal-length brackets and left witnesses', 512)


def run(write):
    probes()
    print('Direct pairs, fibers and transfer tests through eight', *small_direct())
    lengths = [row(n) for n in LENGTHS]
    table('cubic-lengths.csv', 'length cube_root prefix sufficient_length next_length',
          lengths, write)
    certs = [certificate(DEFAULT, r) for r in RANKS]
    table('cubic-switches.csv',
          'rank left right denominator left_sites weight_numerator weight_denominator '
          'max_bands score_over_leading_floor15 lifted_over_score_floor15', certs, write)
    check(guaranteed(DEFAULT) == 310 and guaranteed(10**18+1) == 31248, 'Lean examples')
    print('Length, guaranteed switches, next sufficient length', DEFAULT,
          guaranteed(DEFAULT), size(311))
    print('Switch grid at rank 310', *bracket(DEFAULT, 310))
    for z in (Q(2903, 10**8), Q(58027, 2*10**9)):
        print('Isolated rank, sites, weight, bands, ratio, normalized half',
              *pattern_audit(DEFAULT, 310, z))
    check(side(DEFAULT, 309, 29, 10**6) == 0, 'unresolved example')
    print('Site bounds at weight 29/1000000', *count_range(DEFAULT, Q(29, 10**6)))
    print('All cubic-switch checks passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--length', type=int)
    parser.add_argument('--weight', type=Q)
    parser.add_argument('--rank', type=int)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.length is None and args.weight is None and args.rank is None:
        run(args.write)
        return
    check(not args.write, 'write takes no query')
    n = DEFAULT if args.length is None else args.length
    check(2 <= n <= MAX_N, 'length range')
    print('Length, cube root, guaranteed prefix, current and next thresholds', *row(n))
    if args.rank is not None:
        r = args.rank
        check(1 <= r <= MAX_N, 'rank range')
        print('Sufficient length at this rank', size(r))
        if r <= min(guaranteed(n), MAX_RANK):
            print('Switch lies strictly between left/base and right/base. Left, right, base',
                  *bracket(n, r))
        elif r > guaranteed(n):
            print('The cubic bound does not reach this rank.')
        else:
            print('Bracket display stops at rank', MAX_RANK)
    if args.weight is not None:
        check(args.weight > 0, 'positive weight')
        print('Examined ranks', min(guaranteed(n), MAX_RANK))
        print('Support size bounds', *count_range(n, args.weight))


if __name__ == '__main__':
    main()
