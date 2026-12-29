"""Exact spacing tests and a cross-check of both Lean tables against the CSV files.

Examples:
    python -B checks/spacing_certificates.py
    python -B checks/spacing_certificates.py --trial 1/2 1.1
The two arguments are z and b. Decimal strings and fractions are read exactly.
"""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import re

from spacing import SCALE, polynomial, require

ROOT = Path(__file__).resolve().parents[1]
FINE = 10**21


def crossing_sign(p, q, j):
    """Return q^(j+2) times Q_j(p/q)."""
    if q <= 0 or p <= q or j < 1:
        raise ValueError("require p > q > 0 and j >= 1")
    return (j * (p-q) - q) * p**(j+1) + 2 * (p*p-q*q) * q**j


def pivot(p, q):
    """Find the first positive j with Q_j >= 0, independently of z."""
    if q <= 0 or p <= q:
        raise ValueError("the pivot requires b > 1 and a positive denominator")
    low, high = 0, (p-1)//(p-q)
    while high-low > 1:
        mid = (low+high)//2
        if crossing_sign(p, q, mid) < 0:
            low = mid
        else:
            high = mid
    require(crossing_sign(p, q, high) >= 0, "missing pivot")
    require(not low or crossing_sign(p, q, low) < 0, "nonminimal pivot")
    return high


def trial(z, base):
    """Return (index, sign of b minus rho). No positive pivot is needed at b <= 1."""
    if z <= 0 or base <= 0:
        raise ValueError("z and b must be positive")
    if base <= 1:
        return None, -1
    p, q = base.numerator, base.denominator
    j = pivot(p, q)
    r = polynomial(z.numerator, z.denominator, j, p, q)
    return j, (r > 0)-(r < 0)


def lean_rows(module, name, columns):
    path = ROOT/'lean'/'WordBases'/('FoldSpace'+module+'.lean')
    text = path.read_text(encoding='utf-8-sig')
    found = re.findall(r'^def '+name+r' : List \w+ := \[\n(.*?)\]$', text, re.M | re.S)
    require(len(found) == 1, "cannot locate "+name)
    rows = []
    for line in found[0].splitlines():
        match = re.fullmatch(r'\s*⟨(\d+(?:, *\d+)*)⟩,?', line)
        require(match and len(match[1].split(',')) == columns, "malformed "+name+" row")
        rows.append(tuple(map(int, match[1].split(','))))
    return rows


def csv_rows(name, header):
    path = ROOT/'evidence'/('spacing-'+name+'.csv')
    with path.open(encoding='utf-8-sig', newline='') as data:
        rows = csv.reader(data)
        require(next(rows) == header.split(','), "incorrect header")
        return [tuple(map(int, row)) for row in rows]


def verify_rates(rows, lean):
    require(len(rows) == 20 and rows == lean, "weight rows disagree")
    for a,b,k,l,u in rows:
        require(min(a,b,k)>0 and u == l+1 and l>SCALE, "invalid interval")
        require(polynomial(a,b,k,l) <= 0 < polynomial(a,b,k,u), "bad rate bracket")
        require(crossing_sign(l,SCALE,k) > 0, "upper neighbor wins")
        require(k == 1 or crossing_sign(u,SCALE,k-1) < 0, "lower neighbor wins")
        j, low = trial(Fraction(a,b), Fraction(l,SCALE))
        require(j == k and low <= 0, "lower endpoint")
        require(trial(Fraction(a,b), Fraction(u,SCALE)) == (k,1), "upper endpoint")


def verify_switches(rows, lean):
    require(len(rows) == len(lean) == 32, "missing switch rows")
    require(rows == [r[:6] for r in lean], "switch rows disagree")
    for i,(k,n,l,u,a,b,p) in enumerate(lean, 1):
        require(k == i and n == k+1 and l > 0 and u == l+1 and b == a+1, "index or width")
        require(a*FINE <= p*SCALE < (p+1)*SCALE <= b*FINE, "coarse rate interval")
        require(crossing_sign(p,FINE,k) < 0 < crossing_sign(p+1,FINE,k), "switch root")
        require(polynomial(l,SCALE,k,p,FINE) >= 0, "weight below")
        require(polynomial(u,SCALE,k,p+1,FINE) <= 0, "weight above")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trial', nargs=2, type=Fraction, metavar=('Z','B'))
    args = parser.parse_args()
    if args.trial is not None:
        z, base = args.trial
        if z <= 0 or base <= 0:
            parser.error("z and b must be positive")
        k, sign = trial(z, base)
        print(f'z = {z}, b = {base}, test spacing = {k if k else "unneeded"}')
        print({-1: 'b < rho. No constant multiple of b^n suffices.',
               0: 'b = rho. The bound b^n is sharp in exponential rate.',
               1: 'b > rho. The bound b^n holds at every length.'}[sign])
        return
    rates = csv_rows('rates', 'a,b,gap,rate_lower,rate_upper')
    switches = csv_rows('crossings', 'gap,next,weight_lower,weight_upper,rate_lower,rate_upper')
    verify_rates(rates, lean_rows('Samples','samples',5))
    verify_switches(switches, lean_rows('Tables','switches',7))
    print('OK  20 rate brackets and unique spacings. Both endpoints retested by the single-spacing rule.')
    print('OK  32 switches. Both rate and weight enclosed at scale 10^12 using witnesses at scale 10^21.')
    print('OK  52 CSV rows match the explicit Lean lists. Run replay.py for proof checking.')


if __name__ == '__main__':
    main()
