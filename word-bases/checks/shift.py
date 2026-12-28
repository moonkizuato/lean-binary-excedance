"""Regenerate the three-term certificates and test the mirror family.

The finite checks use arbitrary-precision integers and no Lean output logs.
A direct loop uses no sieve or folding on the small widths. A second
loop tests every folded triple in the middle range with exact gcds.
"""
import argparse
import ast
import csv
import io
import json
from itertools import combinations, chain
from math import comb, gcd, isqrt
from pathlib import Path
from shift_raw import DATA, absolute, interlaces, score, words
from verify import require

LIB = DATA.parent/'lean'/'WordBases'


def literal(name, item):
    text = (LIB/(name+'.lean')).read_text(encoding='utf-8-sig')
    body = text.split('def '+item+' : List ',1)[1].split(':=',1)[1].split(']',1)[0]
    return ast.literal_eval(body.strip()+']')


def chains(n,h):
    # Scatter 2h separators among q indistinguishable objects.
    # Index i in a pair accounts for exactly i compulsory strict steps.
    for bars in combinations(range(1,n+h+1),2*h):
        x = tuple(b-j//2 for j,b in enumerate(bars))
        yield x[::2],x[1::2]


def early():
    rows, wins = [], []
    for n in range(3,16):
        total = 0
        for t,y in chains(n,3):
            require(1<=t[0] and y[-1]<=n+1 and interlaces(t,y),'chain')
            total += 1
            v = score(n,t,y)
            if abs(v) == 1:
                e = tuple(i for i in range(1,n+1) if i not in t)
                wins.append((n,t,y,v,e,words(n,1,e,y)))
                require(absolute(n,1,e,y)==1,'small raw determinant')
        require(total==comb(n+3,6),'number of keys')
        rows.append(total)
    require(wins==[(6,(2,3,5),(3,5,6),-1,(1,4,6),(31,59,62,111,123,125))],
            ('unique winner',wins))
    return dict(count=sum(rows),by_width=rows,wins=wins)


def medium():
    total = survivors = 0
    for n in range(16,128):
        row = [comb(n,j) for j in range(n//2+1)]
        found = []
        for r,s,t in combinations(range(len(row)),3):
            total += 1
            x,y,z = row[r],row[s],row[t]
            d = gcd(y,z)
            if z <= (n+2)*y and d <= (n+2)*x and gcd(x,d)==1:
                found.append((r,s,t))
        require(found==[(0,1,2)],('folded gate',n,found))
        survivors += len(found)
        # All orderings of unfolded cuts from the surviving three folds.
        cuts = (1,2,n-2,n-1,n)
        for a,b,c in combinations(cuts,3):
            if {min(i,n-i) for i in (a,b,c)}!={0,1,2}:
                continue
            require(c==n,'endpoint')
            for v in range(b+1,n+1):
                length = n+1-v
                if 2*(length+1) < n:
                    continue
                require((a,b)==(1,2),'pair at the left')
                require(abs(score(n,(a,b,c),(2,v,n+1)))!=1,'edge residual')
    return dict(total=total,survivors=survivors)


def is_prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def bridge(lo,hi,cap,label):
    witness = literal('ShiftPrime',label)
    require(all(is_prime(p) and cap<p for p in witness),label)
    for n in range(lo,hi+1):
        require(any(n-cap<=p<=n<2*p for p in witness),('prime gap',n))
    return dict(low=lo,high=hi,primes=len(witness),max_gap=cap)


def bound(A,R,L,U):
    m = max(A,2*L)
    z = L
    while z>1 and comb(m,L) <= (m+2)*comb(m,z-1):
        z -= 1
    if 2*z<U or comb(m,L) <= (m+2)*comb(m,z-1):
        return None
    K = comb(U,z)
    X = K*2**(U-1)
    method = 'constant'
    if (U-1)*K < m:
        X,method = 1,'zero'
    elif R<z and comb(m,R)<X:
        X,method = comb(m,R),'prime'
    if comb(m,z) > (m+2)*K*X:
        return z,method
    return None


def fences():
    # Check base and the worst induction ratio; it decreases thereafter.
    require(1282**9*9**640 < 10**640 and 9*1284**9 <= 10*1282**9, 'large powers')
    require(10**3*9**18 <= 4**9*32**8*9**3,'central comparison')
    tables = []
    for A,B,R in [(128,127,11),(256,639,21),(1280,639,640)]:
        L = 3
        bands = []
        while L <= B:
            U = L
            while U<B and bound(A,R,L,U+1):
                U += 1
            result = bound(A,R,L,U)
            require(result is not None,('cannot certify',A,L,U))
            z,method = result
            K = comb(U,z)
            m = max(A,2*L)
            require(0<z<=L<=U<=2*z and (m+2)*comb(m,z-1)<comb(m,L),'left bound')
            require(comb(m,z)>(m+2)*K*(
                1 if (U-1)*K<m else min(K*2**(U-1), comb(m,R) if R<z else K*2**(U-1))),
                'right bound')
            bands.append((U,z))
            tables.append((A,R,L,U,z,m,method))
            L = U+1
        require(bands == literal('ShiftFortyThree','bands'+str(A)),('certificate',A))
    require(len(tables) == 43,'number of ranges')
    return tables


def build(p,r,u,marks):
    a = 2*p*r-p-1
    n = 2*r*(2*p+1)-1
    require(1<=p and 0<=u<r-2*p and 0<len(marks)%2 and
            1<=marks[0] and marks[-1]<a and tuple(sorted(set(marks)))==marks,'parameters')
    # Reverse the ordered alternating marks as a whole. Ends at a and n
    # are included once. The terminal singleton is separate.
    center = (a+p,a+p+1, a+p+1,a+2*p+1,
              a+2*p+1+u,a+2*p+1+r, a+2*r-u,n-a)
    seq = marks+(a,)+center+tuple(n-j for j in reversed(marks))+(n,n,n+1)
    return n,seq[::2],seq[1::2]


def mirror():
    p,r,d = 1,11,4
    a = 2*p*r-p-1
    n = 2*r*(2*p+1)-1
    z = [(-1)**j*comb(n,j) for j in range(n+1)]
    total = 0
    examples = []
    for marks in combinations(range(1,a),2*d+1):
        for u in range(r-2*p):
            k,t,y = build(p,r,u,marks)
            require(k==n and len(t)==len(y)==15 and interlaces(t,y),'mirror chain')
            require(sum((b-c)*z[j] for c,b,j in zip((0,)+y,y,t)) == -1,'mirror score')
            require(tuple(chain.from_iterable(zip(t,y)))[:2*d+1]==marks and
                    t[d+3]-a-2*p-1==u,'inverse on output')
            total += 1
            if total in (1,415701,831402):
                e = tuple(j for j in range(1,k+1) if j not in t)
                require(absolute(n,1,e,y)==1,'mirror B determinant')
                examples.append(dict(ordinal=total,marks=marks,u=u,cuts=t,heavy=y))
    require(total==(r-2*p)*comb(a-1,2*d+1)==831402,'family size')
    extra = 0
    for p in range(1,7):
        for r in range(2*p+1,2*p+6):
            a = 2*p*r-p-1
            for ell in sorted({1,2*((a-2)//4)+1,2*((a-2)//2)+1}):
                for u in range(r-2*p):
                    for seq in (tuple(range(1,ell+1)),tuple(range(a-ell,a))):
                        k,t,y = build(p,r,u,seq)
                        require(interlaces(t,y) and score(k,t,y)==-1,'general family')
                        extra += 1
    return dict(N=n,H=2*d+7,constructed=total,raw_examples=examples,additional_checks=extra)


def run(write=False):
    tables = fences()
    result = dict(early=early(),medium=medium(),
        prime_intervals=[bridge(128,255,11,'firstPrimes'),bridge(256,1279,21,'nextPrimes')],
        ranges=len(tables),mirror=mirror())
    s = io.StringIO()
    c = csv.writer(s,lineterminator='\n')
    c.writerow(('row_min','r_cap','L','U','z','m','method'))
    c.writerows(tables)
    for name,data in [('shift-fences.csv',s.getvalue()),
                      ('shift-certificate.json',json.dumps(result,indent=2,sort_keys=True)+'\n')]:
        if write:
            (DATA/name).write_bytes(data.encode())
        require(data.encode()==(DATA/name).read_bytes(),name)
    print('OK  3 <= N <= 15:',result['early']['count'],'chains, one winner.')
    print('OK  16 <= N <= 127:',result['medium']['total'],'folded triples,',
          result['medium']['survivors'],'survivors, none yields a unit.')
    print('OK  Prime intervals,',len(tables),'ranges, and constants for t >= 640.')
    print('OK  All',result['mirror']['constructed'],'mirror keys at (65,15),',
          len(result['mirror']['raw_examples']),'direct B determinants,',
          result['mirror']['additional_checks'],'additional sample checks.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    run(cli.parse_args().write)
