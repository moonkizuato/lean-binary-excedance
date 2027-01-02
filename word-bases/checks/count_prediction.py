"""Distribution and prediction for the rank-two three-point count.

The sampling interval includes both 675000001 and the requested endpoint.
Without arguments, replay the integer calculations and check the tables.
Every threshold decision uses integers or fractions. Cost estimates are
reported as enclosures. No floating point root or logarithm is required.
"""
import argparse
from fractions import Fraction as Q
from math import isqrt
from random import Random

import two_grid_points as grid
from cubic_switches import table


START, FIRST, LIMIT = grid.START, grid.FIRST, grid.MAX_N
BITS = grid.PREFIX[:-1]
E = tuple(27*b-62*i for i, b in enumerate(BITS))
JUMPS = tuple(b-a for a, b in zip(grid.PREFIX, grid.PREFIX[1:]))
ATOM = (0, 18, -18, 27, 18, 36)
SCALE = 10**16
LENGTHS = (START, START+1, START+2, START+3, 675020001, 675020002,
           675040005, 675580125, 675580126, 675580127, 675580128,
           675580129, 10**9, 1350000000, 10**10, 10**11, 10**12,
           10**12+1, 10**15, 10**18, 10**24, 10**30, 10**60, 10**120, LIMIT)
SHIFTS = (Q(-3,2), -1, Q(-1,2), 0, Q(1,6), Q(1,2), Q(2,3), Q(8,9),
          Q(17,18), Q(35,36), Q(99,100), 1, Q(101,100), Q(37,36), Q(19,18),
          Q(10,9), Q(7,6), Q(3,2), 2, Q(5,2), 3, Q(7,2))
BEST = Q(40,93)


def check(ok, context):
    if not ok:
        raise ValueError(context)


def length(n):
    check(type(n) is int and START <= n <= LIMIT, 'length range')


def rational(x):
    check(type(x) in (Q, int), 'integer or fraction')
    return Q(x)


def law(x):
    x = rational(x)
    return sum(min(62, max(0, x-e)) for e in E)*Q(1,1674)


def success(z):
    a = 27*rational(z)-Q(27,2)
    return law(a+27)-law(a)


def nearest(n, z=1, down=False):
    """Round T(n)+z. A square-root floor suffices when rounding up at ties."""
    length(n)
    z = rational(z)+Q(1,2)
    p, q = z.numerator, z.denominator
    r = 27*(n-1)*(31*q)**2
    u = isqrt(r)
    y, rem = divmod(u+27*p, 27*q)
    return y-155000-int(down and rem == 0 and u*u == r)


def compare(n, x):
    """Sign of D(n)-x, taking the sign before squaring."""
    length(n)
    x = rational(x)
    p, q = x.numerator, x.denominator
    a = 27*(grid.count(n)+155000)*q-p
    v = a*a-27*(n-1)*(31*q)**2
    return -1 if a < 0 or v < 0 else int(v > 0)


def floor_sum(n, m, a, b):
    """Sum floor((a*j+b)/m) for 0 <= j < n, with either slope sign."""
    check(n >= 0 and m > 0, 'floor sum range')
    ans = 0
    while n:
        u, a = divmod(a, m)
        v, b = divmod(b, m)
        ans += n*(n-1)//2*u+n*v
        # Reflect the integer lattice points under the line.
        n, b = divmod(a*n+b, m)
        if n == 0:
            break
        m, a = a, m
    return ans


def early(i, t, j, count, x, label):
    """Count D<x at time L+t, using the specified count offset label."""
    excess = E[i]+27*label-x
    if excess <= 0:
        return count
    p, q = excess.numerator, excess.denominator
    r = 27*t-(4*i*i)%27
    a = 961*r*q*q-p*p-124*(27*j+i)*p*q
    return min(count, max(0, 1+(a-1)//(124*27*p*q)))


def column(i, j, count, x):
    """Whole cells in one residue m=27*j+i using the surrogate on the tail."""
    x = rational(x)
    rho = min(Q(1), max(Q(0), (x-E[(i+1)%27])/62))
    p, q = rho.numerator, rho.denominator
    d = 27*q*q
    a = -216*p*q
    b = 4*((i+1)*q-p)**2
    total = count*(4*(i+1)**2//27)-floor_sum(count, d, a, b+a*j)
    for t in range(1, JUMPS[i]):
        total += early(i, t, j, count, x, t)-early(i, t, j, count, x, JUMPS[i])
    return total


def tail(m, n, x):
    """Count from L_m+1 to n, inclusive. The cell may be incomplete."""
    a, u = grid.blocks(m)
    rho = min(Q(1), max(Q(0), (x-E[(m+1)%27])/62))
    cut = 1+4*(m+1-rho)**2//27
    return (sum(compare(k, x) < 0 for k in range(a+1, min(u, n+1))) +
            max(0, n-max(u-1, cut)))


def below(n, x):
    """Exact count of D<x, for arbitrary rational x, including at squares."""
    length(n)
    x = rational(x)
    if x <= -26 or x > 80:
        return (n-START+1)*int(x > 80)
    m = isqrt(27*(n-1)//4)
    ans = int(x > 0)+tail(m, n, x)
    for i in range(27):
        count = (m-FIRST-i+26)//27
        if count:
            ans += column(i, 2500, count, x)
    return ans


def equal(n, x):
    """Rational D is integral. It can only occur at n=1+3*u^2."""
    length(n)
    x = rational(x)
    u = isqrt((n-1)//3)
    return sum((u-i)//6-2499 for i, v in enumerate(ATOM) if x == v)


def histogram(n, z=1, down=False):
    """Exact signed counts of C-round(T+z) through n."""
    length(n)
    z = rational(z)
    q = z//1
    rows, a = {}, 0
    for w in range(-2-q, 4-q):
        x = 27*(z+w)+Q(27,2)
        b = below(n, x)+(0 if down else equal(n, x))
        check(b >= a, 'ordered error cuts')
        rows[w] = b-a
        a = b
    check(a == n-START+1, 'all signed errors')
    return rows


def log_unit(a, b):
    """Rational enclosure of log(a/b), with 1 <= a/b <= 2."""
    check(0 < b <= a <= 2*b, 'log reduction')
    t = Q(a-b, a+b)
    s, v = Q(0), t
    for j in range(24):
        s += 2*v/(2*j+1)
        v *= t*t
    return s, s+2*v/(49*(1-t*t))


def harmonic_range(m):
    """One trapezoidal estimate plus a telescoping bound on its error."""
    check(m >= FIRST, 'cell index')
    r = (m//FIRST).bit_length()-1
    a, b = log_unit(2, 1)
    c, d = log_unit(m, FIRST << r)
    l = (Q(1,FIRST)-Q(1,m))/2
    h = (Q(1,FIRST**2)-Q(1,m*m))/8
    return a*r+c+l, b*r+d+l+h


def tick(n):
    """Lower endpoint for T(n), in units of 1/SCALE."""
    return isqrt(27*(n-1)*(31*SCALE)**2)//27-155000*SCALE


def partial(m, n):
    """Enclose the two unfinished variations after the preceding full cells."""
    a, b = grid.blocks(m)
    u = min(b, n)
    ta, tu, tn = tick(a), tick(u), tick(n)
    rises = (u-a-1)*SCALE-(tu-ta)
    falls = tn-tu-SCALE
    return tuple(Q(max(0,rises+e)+max(0,falls+e), SCALE) for e in (-1,1))


def variation_range(n):
    """Guaranteed bounds for the minimum total variation for perfect fitting."""
    length(n)
    m = isqrt(27*(n-1)//4)
    low, high = harmonic_range(m)
    p, q = partial(m, n)
    base = Q(70*(m-FIRST)+E[m%27],27)
    delta = Q(1,2000) if m > FIRST else 0
    return (max(Q(0), base-Q(961,27)*high-delta+p),
            base-Q(961,27)*low+delta+q)


def scaled_cost(n):
    """Outward rounding in millionths. Even a huge endpoint keeps a narrow band."""
    a, b = variation_range(n)
    u, v = (10**6*a)//1, -((-10**6*b)//1)
    check(0 <= u <= v <= u+1002, 'variation band width')
    return u, v


def clash(p):
    """First pair of forced opposite decisions within the first 30 rises."""
    check(type(p) is int and 1 <= p <= 62, 'period range')
    get = lambda k: 62*(k//27)+BITS[k%27]
    for i in range(30):
        for j in range(i+1):
            for r, s in ((j,i),(i,j)):
                a, b = get(r), get(s+1)-1
                if (a-b)%p == 0:
                    return p, r, s, a, b, a%p, grid.blocks(FIRST+i)[1]
    return None


def hits(n):
    values = histogram(n)
    return (n, grid.count(n), nearest(n), n-START+1,
            *(values[w] for w in range(-2,3)), *scaled_cost(n))


def shift_row(z, n=10**12):
    z = rational(z)
    return (z, success(z), int(success(z) == BEST),
            histogram(n,z).get(0,0), histogram(n,z,True).get(0,0))


def rational_row(x, n=10**12):
    x = rational(x)
    return x, law(x), below(n, x), equal(n, x)


def witnesses():
    ds = [clash(p) for p in range(1,62)]
    check(clash(62) is None and max(row[-1] for row in ds) == 675580128,
          'short periods')
    check(ds[45][3:5] == (22,68), 'last conflict')
    check(all(((k%62 in BITS) == (k%46 in BITS)) for k in range(68))
          and 68%62 not in BITS and 68%46 in BITS, 'agreement ends at 68')
    check(grid.count(675580127) == 68 and grid.count(675580128) == 69,
          'count at first universal exclusion')
    for p in range(1,62):
        check(any((p*s)%62 in (6,31) for s in range(1,32)), 'period obstruction')
    print('Periods excluded, last pair and first joint cutoff', len(ds), *ds[45][3:5], ds[45][-1])
    return ds


def direct_counts(n):
    """Independent unit-correction frequency check, one interval per value of C.

    On [a,b], C=k. Then C-pred >= w exactly when
    3844*(n-1) < 27*(2*(k+155000-w)-1)^2.
    """
    a, last = START, grid.count(n)
    larger = [n-START+1, 0, 0, 0, 0, 0]
    for k in range(last+1):
        b = min(n, grid.nth(k+1)-1)
        y = 2*(k+155000)+1
        for i in (1,2,3,4):
            cut = 1+(27*y*y-1)//3844
            if cut >= a:
                larger[i] += min(b, cut)-a+1
            y -= 2
        a = b+1
    check(a == n+1, 'last constant interval')
    return [v-w for v,w in zip(larger,larger[1:])]


def direct_variation(n):
    """Independent root enclosure by accumulating the cost of each rise and fall."""
    m = isqrt(27*(n-1)//4)
    price = 0
    a = START
    x = tick(a)
    for j in range(FIRST, m):
        u, b = grid.blocks(j)[1], grid.blocks(j+1)[0]
        y, z = tick(u), tick(b)
        price += (u-a-2)*SCALE+(z-y)-(y-x)
        a, x = b, z
    # Each difference of truncated trends errs by less than one scaled unit.
    slack = 2*(m-FIRST)
    l, r = partial(m, n)
    return Q(price-slack,SCALE)+l, Q(price+slack,SCALE)+r


def path_probe(steps=600000):
    """Direct recurrence, truncating only the trend to a 1e-16 grid.

    Check the projected path, including its exact half decisions in this
    auxiliary integer model, against band endpoints and independent ranges.
    """
    c = total = ups = downs = 0
    half = SCALE//2
    f = half
    for n in range(START, START+steps):
        s = 27*(n-1)
        m = isqrt(s//4)
        c += 1 <= s-4*m*m <= 65
        t = tick(n)
        y = c*SCALE-t
        g = max(y-half, min(y+half, f))
        total += abs(g-f)
        f = g
        j, r = divmod(t+g, SCALE)
        if r == half:
            down = j%62 in BITS
            check(c == j+int(not down), 'decision on a tie')
            ups += not down
            downs += down
            if n <= 675580127:
                check((j%46 in BITS) == down, 'short table')
        else:
            check(c == j+int(r > half), 'rounding away from a tie')
        if (n-START)%10000 == 0 or n in (675580127,675580128,START+steps-1):
            lo, hi = direct_variation(n)
            a, b = variation_range(n)
            check(lo <= Q(total,SCALE) <= hi and a <= lo <= hi <= b, 'prefix cost')
    print('Truncated path lengths, upward ties, downward ties', steps, ups, downs)


def probe_columns():
    rng = Random(675580128)
    for _ in range(4096):
        n, d = rng.randrange(64), rng.randrange(1,1024)
        a, b = rng.randrange(-1024,1025), rng.randrange(-1024,1025)
        check(floor_sum(n,d,a,b) == sum((a*k+b)//d for k in range(n)), 'signed floors')
    probes = 0
    for i in range(27):
        for z in range(32):
            j, count = (2500 if z < 16 else 10**rng.randrange(4,95)), rng.randrange(1,12)
            m = 27*j+i
            if z%4 < 2:
                # A cut extremely close to a short-block discrepancy.
                t = 1+z%max(1,JUMPS[i]-1)
                label = t if z%4 == 0 else JUMPS[i]
                x = E[i]+27*label-Q(961*(27*t-4*i*i%27),124*(m+27*(count//2)))
            else:
                x = Q(rng.randrange(-2600,8100),100)
            expected = 0
            for k in range(count):
                cell = m+27*k
                expected += tail(cell,grid.blocks(cell+1)[0],x)
            check(column(i,j,count,x) == expected, ('residue sum',i,j,count,x))
            probes += count
    print('Signed floor probes, columns and individual cells', 4096, 27*32, probes)


def point_probes():
    rng = Random(53401)
    for u in range(15000, 15000+4096):
        n = 3*u*u+1
        x = ATOM[u%6]
        prev = 0 if n == START else equal(n-1,x)
        check(compare(n,x) == 0 and equal(n,x)-prev == 1, 'exact tie')
    xs = (Q(-27,2), -18, 0, Q(27,2), 18, 27, 36, Q(81,2), Q(135,2))
    doubled = [int(2*x) for x in xs]
    through = START+600000-1
    less, same = [0]*len(xs), [0]*len(xs)
    c = 0
    for n in range(START, through+1):
        # Reconstruct C locally from the defining square condition.
        s = 27*(n-1)
        c += 1 <= s-4*isqrt(s//4)**2 <= 65
        w = 31**2*s*4
        z = 54*(c+155000)
        for i,x in enumerate(doubled):
            v = (z-x)**2
            less[i] += v < w
            same[i] += v == w
    for i,x in enumerate(xs):
        check((below(through,x),equal(through,x)) == (less[i],same[i]), 'direct cut')
    for i in range(1024):
        n = rng.randrange(START+1, 10**rng.randrange(9,201))
        if i%4 == 0:
            m = isqrt(27*(n-1)//4)
            n = grid.blocks(m)[0]+rng.choice([0,1,2,3,4])
            if n <= START:
                n = START+1
        x = Q(rng.randrange(-26000,80001),1000)
        check(below(n,x)-below(n-1,x) == (compare(n,x)<0), 'difference at a large n')
        check(law(x)+law(54-x) == 1, 'symmetry')
    print('Equality lengths, direct comparisons, large endpoint differences',
          4096, 600000*len(xs), 1024)


def run(write=False):
    check(sum(JUMPS) == 62 and set(JUMPS) == {2,3}, 'blocks')
    check([success(i)*3348 for i in range(-1,4)] == [53,901,1440,901,53], 'five frequencies')
    for i in range(-2000,4001):
        z = Q(i,1000)
        check(success(z) <= BEST and (success(z) == BEST) == (17 <= 18*z <= 19), 'plateau')
    ds = witnesses()
    probe_columns()
    point_probes()
    path_probe()
    n = 10**12
    direct = direct_counts(n)
    check(list(hits(n)[4:9]) == direct, 'constant-interval histogram')
    print('Intervals checked through a trillion', grid.count(n)+1)
    print('Signed frequencies as counts', *direct)
    a, b = direct_variation(n)
    l, r = variation_range(n)
    check(l <= a <= b <= r, 'trillion cost')
    print('Complete cell costs, direct variation enclosure in millionths',
          isqrt(27*(n-1)//4)-FIRST, a*10**6//1, -((-b*10**6)//1))
    table('predict-lengths.csv',
          'length count guess sample minus2 minus1 correct plus1 plus2 cost_min_e6 cost_max_e6',
          [hits(n) for n in LENGTHS], write)
    table('predict-shifts.csv','shift limit optimal hits_half_up hits_half_down',
          [shift_row(z) for z in SHIFTS], write)
    table('predict-cuts.csv','threshold limiting_cdf strictly_below equal',
          [rational_row(x) for x in CUTS], write)
    table('predict-periods.csv','period cell_down cell_up down up residue cutoff', ds, write)
    print('All count-prediction checks passed')


CUTS = tuple(sorted(set(E) | {v+62 for v in E} | {27, 15, Q(-27,2), Q(27,2), Q(81,2), Q(135,2)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--length', type=int)
    parser.add_argument('--shift', type=Q)
    parser.add_argument('--cut', type=Q)
    parser.add_argument('--period', type=int)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if all(x is None for x in (args.length,args.shift,args.cut,args.period)):
        run(args.write)
        return
    check(not args.write, 'write takes no query')
    if args.period is not None:
        print('First conflict among the first 30 rises', clash(args.period))
        if args.length is None and args.shift is None and args.cut is None:
            return
    n = 10**12 if args.length is None else args.length
    length(n)
    z = Q(1) if args.shift is None else args.shift
    x = Q(18) if args.cut is None else args.cut
    print('Endpoint, sample size and exact count', n, n-START+1, grid.count(n))
    print('Correction, prediction with half up, half down, limiting hit rate',
          z, nearest(n,z), nearest(n,z,True), success(z))
    for down in (False,True):
        values = histogram(n,z,down)
        print('Half down' if down else 'Half up', 'signed counts',
              {k:v for k,v in values.items() if v})
    print('Cut, limit, strictly below, equal', *rational_row(x,n))
    print('Minimum variation bounds in millionths', *scaled_cost(n))


if __name__ == '__main__':
    main()
