"""Exact polynomial tests for the sharp weight threshold of sum fibers.

The first table certifies all scalar inequalities of the induction, including
its small cases, by expanding at 17/20. The second is a separate exhaustive
check on active states through length five. No floating point or CAS is used.
Pass --write to regenerate the two public CSV files.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import argparse
import csv
import io


OUT = Path(__file__).resolve().parents[1] / 'evidence'
ONE = Counter({0: 1})


def check(ok, label):
    if not ok:
        raise ValueError(label)


def move(p, shift, multiple=1):
    return Counter({i+shift: multiple*v for i, v in p.items() if v})


def minus(a, b):
    p = a.copy()
    p.subtract(b)
    return Counter({i: v for i, v in p.items() if v})


def peak(n):
    """J_n after multiplying by z^n and replacing the argument by z."""
    if n < 0:
        return Counter()
    return Counter({2*(n-j): comb(n-j, j)*2**j for j in range(n//2+1)})


def cap(j):
    return ONE if j == 1 else peak(j)


def shifted(p):
    """Coefficients in increasing order of 20^d p((17+X)/20)."""
    d = max(p, default=0)
    return tuple(sum(v*comb(i, j)*17**(i-j)*20**(d-i)
                     for i, v in p.items() if i >= j) for j in range(d+1))


def positive(p):
    a = shifted(p)
    check(a[0] > 0 and min(a) >= 0, ('strict sign at and above 17/20', p, a))
    return a


def series(values):
    return ' '.join(map(str, values))


def rows(n):
    """Upper bounds for one positive lag, with the factor t=z^2 included."""
    t, y = peak(1), move(ONE, 1)
    if n == 2:
        return [('short', move(ONE+y, 2))]
    if n == 3:
        b = peak(2)
        return [('boundary', b), ('thin', move(ONE+y+t, 2)),
                ('two-small', move(b+t, 2)), ('two-three', move(ONE+t, 3, 2)),
                ('three', move(t+t+ONE, 2))]
    a, b, c, d, e = [cap(n-j) for j in range(1, 6)]
    return [('zero', a), ('thin', move(a+b, 2)), ('two-zero', move(b+b+c, 2)),
            ('two-three', move(a+move(c, 1, 2), 2)), ('two-large', move(a+c+d, 2)),
            ('three', move(move(b, 1, 2)+c+d, 2)),
            ('four', move(b+move(c, 1, 2)+d+e, 2)), ('wide', move(c+c+d+d+e+e, 2))]


ROOT = minus(peak(2), move(ONE, 0, 2))


def certificate():
    out = [('length', 'case', 'bound', 'difference_low_first', 'shifted_low_first')]
    check(shifted(ROOT)[0] < 0 and ROOT == {0: -2, 2: 2, 4: 1}, 'root bracket')
    check(minus(peak(3), move(ONE+peak(1), 2, 2)) == move(ROOT, 2), '303 factor')
    for n in range(2, 20):
        check(peak(n) == move(peak(n-1)+move(peak(n-2), 0, 2), 2), 'peak recurrence')

    def emit(n, case, kind, p):
        vals = series(p.get(i, 0) for i in range(max(p)+1))
        if (n, case, kind) == (3, 'two-three', 'zA'):
            check(p == move(ROOT, 3), 'sharp one-lag factor')
            result = 'z^3*(z^4+2*z^2-2)'
        else:
            result = series(positive(p))
        out.append((n, case, kind, vals, result))

    # A_2 >= 2 follows at the root. A_3 > 2, A_4 > 2 A_2 and
    # the ordinary recurrence then imply D_{j+2} > 2 D_j for j >= 1.
    emit(3, 'growth', '2D', minus(peak(3), move(ONE, 0, 2)))
    emit(4, 'growth', '2D', minus(peak(4), move(peak(2), 0, 2)))
    emit(3, 'growth', 'D', minus(peak(3), peak(2)))
    emit(3, 'thin', 'A', minus(peak(3), move(ONE+move(ONE, 1), 3, 2)))
    for n in range(2, 7):
        for tag, p in rows(n):
            emit(n, tag, 'zA', minus(move(peak(n), 1), p))
            emit(n, tag, 'next', minus(peak(n+1), move(p, 1, 2)))
    return out


@lru_cache(None)
def active(n, lag):
    """Choose a first cell end and its spot directly, then append the tail."""
    if n == 0:
        return (((), 0),)
    out = []
    for end in range(1, n+1):
        for k in range(end):
            head = (0,)*k + (end+lag,) + (0,)*(end-1-k)
            out.extend((head+v, 1+h) for v, h in active(n-end, 0))
    return tuple(out)


def fibers(n, u, v):
    out = defaultdict(Counter)
    for a, h in active(n, u):
        for b, j in active(n, v):
            out[tuple(i+k for i, k in zip(a, b))][h+j] += 1
    return out


@lru_cache(None)
def signs(n, profile, one_lag):
    hist = Counter(dict(profile))
    p = minus(peak(n), hist)
    if not p:
        kind = 'identity'
    elif n == 3 and p == move(ROOT, 2):
        kind = 'root'
    else:
        positive(p)
        kind = 'strict'
    secondary = False
    if one_lag and n >= 2:
        q = minus(move(peak(n), 1), hist)
        if n == 3 and q == move(ROOT, 3):
            secondary = True
        else:
            positive(q)
        positive(minus(peak(n+1), move(hist, 1, 2)))
    return kind, secondary


def sweep():
    out = [('length', 'lags', 'states', 'ordered_pairs', 'targets', 'profiles',
            'tight_all_z', 'extra_at_root', 'one_lag_at_root')]
    for n in range(1, 6):
        # Order lags as u >= v and truncate v and u-v separately at 2n+1.
        # Any difference of two unadjusted digits is at most 2n in modulus.
        for group in ('aligned', 'one', 'both'):
            states = pairs = targets = equal = root = lagroot = 0
            profiles = set()
            for v in range(2*n+2):
                for u in range(v, v+2*n+2):
                    if ('both' if v else 'one' if u else 'aligned') != group:
                        continue
                    states += 1
                    found = fibers(n, u, v)
                    pairs += len(active(n, u))*len(active(n, v))
                    targets += len(found)
                    for w, h in found.items():
                        check(sum(w) == 2*n+u+v, 'total digit weight')
                        profile = tuple(sorted(h.items()))
                        profiles.add(profile)
                        kind, second = signs(n, profile, group == 'one')
                        check((kind == 'identity') == (n == 1 or (u == 0 and w == (2,)*n)),
                              'aligned identity')
                        check((kind == 'root') == (u == 0 and w == (3, 0, 3)), 'root tie')
                        check(second == ((u, v, w) == (1, 0, (3, 3, 1))), 'one-lag equality')
                        equal += kind == 'identity'
                        root += kind == 'root'
                        lagroot += second
            out.append((n, group, states, pairs, targets, len(profiles), equal, root, lagroot))
    return out


def as_csv(table):
    out = io.StringIO()
    csv.writer(out, lineterminator='\n').writerows(table)
    return out.getvalue().encode('ascii')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    cert, states = certificate(), sweep()
    for name, table in [('marked-threshold', cert), ('marked-active', states)]:
        path, data = OUT / (name+'.csv'), as_csv(table)
        if args.write:
            path.write_bytes(data)
        check(path.read_bytes().replace(b'\r\n', b'\n') == data, name)
    print(f'OK  {len(cert)-2} strict polynomial signs on [17/20, infinity) and one exact root factor.')
    a, b, c = (sum(r[j] for r in states[1:]) for j in (2, 3, 4))
    print(f'OK  Lengths 1-5, {a} lag states, {b} ordered pairs, {c} nonempty fibers.')
    print('OK  The only extra aligned tie in these lengths is (3,0,3) at z^4+2z^2=2.')
    print('OK  One-lag bound tight at the root only for (1,0) and (3,3,1), up to exchange.')


if __name__ == '__main__':
    main()
