"""Compare the original B recurrence and the bordered gap determinant.

Pure Python 3.10+. The default replays the complete saved range. --quick
checks its prefix L <= 9. --write replaces only the two named records.
A list of nodes is sorted; rows in different weight layers stay distinct.
"""
import argparse
import csv
import io
import json
from itertools import combinations
from math import comb
from pathlib import Path
from paths import absolute
from verify import det, require

DATA = Path(__file__).resolve().parents[1] / 'evidence'


def border(n, m, cuts, heavy):
    rows = [[hi-lo] + [int(lo <= t < hi) for t in cuts]
            for lo, hi in zip((0,)+heavy, heavy)]
    rows.extend([0] + [(-1)**(r+t)*comb(r,t) for t in cuts]
                for r in range(n,n+m))
    require(len(rows) == len(cuts)+1, 'border size')
    return rows


def interlaces(cuts, heavy):
    return len(cuts) == len(heavy) and all(lo <= t < hi
        for lo,hi,t in zip((0,)+heavy,heavy,cuts))


def score(n, cuts, heavy):
    return sum((hi-lo)*(-1)**t*comb(n,t)
               for lo,hi,t in zip((0,)+heavy,heavy,cuts))


def to_word(k,x):
    require(1 <= x <= k+1,'bad word index')
    return 2**k-1 if x == 1 else 2**(k+1)-1-2**(k+1-x)


def words(n,m,e,y):
    return tuple(sorted([to_word(m+n-2,x) for x in e] +
                        [to_word(m+n-1,x) for x in y]))


def initial(n,h):
    return comb(n+h-2,2*h-2) + ((h-1)*comb(n+h-3,2*h-2) if h>1 else 0)


def raw(last):
    data, witnesses = [], []
    for n in range(1,min(10,last)+1):
        for h in range(1,n+1):
            q = n-h
            previous = set()
            for m in range(min(5,last-n)+1):
                total = nonzero = simple = 0
                accepted = set()
                L = n+m
                Y = list(combinations(range(1,L+1),h))
                for e in combinations(range(1,L),q):
                    t = tuple(i for i in range(1,L) if i not in e)
                    for y in Y:
                        d = absolute(n,m,e,y)
                        require(d == abs(det(border(n,m,t,y))),('border',n,m,e,y,d))
                        total += 1
                        nonzero += d > 0
                        new = m > 0 and (L-1 in e or L in y)
                        if m == 1:
                            ok = interlaces(t,y)
                            if ok:
                                simple += 1
                                require(d == abs(score(n,t,y)),('signed sum',n,t,y))
                            require((ok and d==1) == (new and d==1),('first',n,t,y))
                        if d != 1:
                            continue
                        w = words(n,m,e,y)
                        require(len(set(w)) == n and w not in accepted,'word injectivity')
                        accepted.add(w)
                        if new:
                            witnesses.append(dict(n=n,h=h,m=m,light=e,heavy=y,cuts=t,words=w))
                require(total == comb(L-1,q)*comb(L,h),'rectangle')
                if m == 1:
                    require(simple == comb(n+h,2*h),'stars and bars')
                if m == 0:
                    require(len(accepted) == initial(n,h),'initial formula')
                    delta = 0
                else:
                    inherited = {tuple(2*v+1 for v in w) for w in previous}
                    require(inherited <= accepted,'lift')
                    fresh = accepted - inherited
                    expected = {a['words'] for a in witnesses
                                if (a['n'],a['h'],a['m']) == (n,h,m)}
                    require(fresh == expected,'boundary versus literal lift')
                    delta = len(fresh)
                    if h <= 2 or q <= 1:
                        require(not fresh,'edge rigidity')
                    if h == 3 and m == 1:
                        require(fresh == ({(31,59,62,111,123,125)} if n==6 else set()),
                                'three-heavy row theorem')
                if h == 2:
                    require(len(accepted) == (n-1)**2,'two-heavy count')
                if h == 1:
                    require(len(accepted) == 1,'one-heavy count')
                data.append((n,h,q,m,total,nonzero,len(accepted),delta))
                previous = accepted
    return data, witnesses


def check(last=12,write=False):
    data, examples = raw(last)
    full_count = sum(comb(2*(n+m)-1,n)-comb(n+m-1,n)
                     for n in range(1,11) for m in range(6) if n+m<=last)
    require(sum(d[4] for d in data)==full_count,'total number of sets')
    require(sum(d[7] for d in data)==len(examples),'total number of arrivals')
    head = ('N','H','q','offset','sets','nonzero','units','added')
    out = io.StringIO()
    tab = csv.writer(out,lineterminator='\n')
    tab.writerow(head)
    tab.writerows(data)
    records = {'shift-raw.csv':out.getvalue(),
               'shift-raw.json':json.dumps(examples,indent=2,sort_keys=True)+'\n'}
    if last == 12:
        for name,value in records.items():
            if write:
                (DATA/name).write_bytes(value.encode())
            require((DATA/name).read_bytes() == value.encode(),name)
    else:
        require(not write,'quick is read-only')
        rows = list(csv.reader((DATA/'shift-raw.csv').read_text().splitlines()))
        require(rows[0] == list(head) and
                [tuple(map(int,r)) for r in rows[1:] if int(r[0])+int(r[3])<=last] == data,
                'quick prefix')
        old = json.loads((DATA/'shift-raw.json').read_text())
        require([r for r in old if r['n']+r['m']<=last]==json.loads(records['shift-raw.json']),
                'quick witnesses')
    print('OK  N <= 10, m <= 5, N+m <=',last,'| profiles',len(data),
          '| pairs of determinants',full_count,'| arrivals',len(examples))
    print('OK  B recurrence, gap formula, literal append-one sets, unit counts and witness words.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--quick',action='store_true')
    group.add_argument('--write',action='store_true')
    args = cli.parse_args()
    check(9 if args.quick else 12,args.write)
