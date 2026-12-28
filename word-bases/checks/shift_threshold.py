"""Check the threshold construction on finite instances, independently of Lean.

At the first three positive parameters all mark subsets and available
internal parameters are used. For N=2309 test the two four-heavy keys
and a deterministic sample at every height up to the stated upper limit.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import argparse
import json
from shift_raw import DATA, interlaces, absolute
from verify import require


@lru_cache(None)
def signed(n):
    v = [1]
    for r in range(1,n+1):
        a,b = divmod(-v[-1]*(n-r+1),r)
        require(b==0,'Pascal recurrence')
        v.append(a)
    return v


def test_key(n,t,y):
    require(1<=t[0] and interlaces(t,y) and y[-1]==n+1,'interlacing')
    z = signed(n)
    # Endpoint form of the score.
    value = sum(h*(z[i]-z[j]) for h,i,j in zip(y,t,t[1:])) + y[-1]*z[t[-1]]
    require(value==-1,('not a mirror key',n,t,y))
    return t,y


def four(n,b):
    p,r = divmod(n+1,b*(b+1))
    require(r==0 and p%2 and b%4==2 and b>=6,'ratio')
    x = b*p
    y = (n+x+p)//2
    return test_key(n,(x-1,x,n-x,n),(x,y,n,n+1))


def more(s,u,w,marks):
    n = 84*s+41
    x = 12*s+6
    a = 12*(s-u)
    require(0<=u<=s,'parameter')
    if not marks:
        require(a==0 and w is not None,'empty exterior')
    else:
        require(0<a and 0<len(marks)%2 and 1<=marks[0] and marks[-1]<a,'marks')
    p = 2*u+1
    if w is None:
        mid = (n-a+x+p)//2
        inside = (x-1,x,x,mid,n-x,n-a)
    else:
        require(0<=w<=s,'extra cut')
        c = x+p
        inside = (x-1,x,x,c,c+w,(n-a+c)//2,n-c-w,n-a)
    k = (marks+(a,) if marks else ()) + inside
    if marks:
        k += tuple(n-j for j in reversed(marks))+(n,)
    k += (n,n+1)
    t,y = test_key(n,k[::2],k[1::2])
    # Read the parameters from the actual output and verify the inverse.
    d = (len(t)-4)//2
    require(k[:max(0,2*d-1)]==marks and
            (0 if d==0 else y[d-1])==a and s-a//12==u,'exterior inverse')
    if len(t)%2:
        require((y[d+1]-x-1)//2==u and t[d+2]-y[d+1]==w,'odd inverse')
    else:
        require((y[d+1]-42*s-24)//7==u and w is None,'even inverse')
    return t,y


def total(s,h):
    if h==5:
        return s+1
    if h%2:
        return (s+1)*(s//2+1)*comb(6*s-1,h-6)
    return (s//2+1)*comb(6*s-1,h-5)


def tests(write=False):
    unit = four(41,6)
    outer = more(0,0,0,())
    for t,y in (unit,outer):
        e = tuple(i for i in range(1,42) if i not in t)
        require(absolute(41,1,e,y)==1,'original recurrence')
    rows = []
    for s in range(1,4):
        n = 84*s+41
        tally = Counter()
        for v in range(s+1):
            more(s,s,v,())
            tally[5] += 1
        for d in range(3*s):
            for seq in combinations(range(1,6*s),2*d+1):
                for u in range(s//2+1):
                    for v in [None,*range(s+1)]:
                        t,y = more(s,u,v,seq)
                        tally[len(t)] += 1
        require(set(tally)==set(range(5,6*s+6)),'height coverage')
        require(all(tally[h]==total(s,h) for h in tally),'coefficient formula')
        rows.append(dict(s=s,N=n,counts=dict(sorted(tally.items()))))
    n = 2309
    pair = [four(n,b) for b in (6,10)]
    require(pair==[((329,330,1979,2309),(330,1347,2309,2310)),
                   ((209,210,2099,2309),(210,1270,2309,2310))],'common width')
    s = 27
    samples = 0
    for h in range(5,6*s+6):
        val = set()
        if h==5:
            val = {more(s,s,w,()) for w in range(s+1)}
        else:
            marks = tuple(range(1,h-4-(h%2)))
            for u in range(s//2+1):
                val.add(more(s,u,u if h%2 else None,marks))
        require(len(val)==(s+1 if h==5 else s//2+1) and
                all(len(t)==h for t,y in val),'common height sample')
        samples += len(val)
    evidence = dict(complete_mark_ranges=rows,common_width=n,four=pair,
                    other_samples=samples,raw_width=41)
    raw = (json.dumps(evidence,indent=2,sort_keys=True)+'\n').encode()
    dst = DATA/'shift-threshold.json'
    if write:
        dst.write_bytes(raw)
    require(dst.read_bytes()==raw,'threshold record')
    count = sum(sum(r['counts'].values()) for r in rows)
    print('OK ',count,'generated keys for s=1,2,3. Two original B determinants at N=41.')
    print('OK  N=2309: two four-heavy keys and',samples,'more keys across H=5..167.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    tests(cli.parse_args().write)
