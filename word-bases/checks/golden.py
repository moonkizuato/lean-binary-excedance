"""Independent checks for the displaced reflection. Python 3.10+, standard library.

Index t starts at zero. The direct determinant path evaluates the original
B recurrence, performs integer triangular column operations, then runs
Bareiss elimination. The border and score tests are separate.
"""
from __future__ import annotations
import argparse
from collections import Counter
import csv
from itertools import combinations
import io
import json
from math import comb
from random import Random
from shift_raw import DATA, border, interlaces, words, score
from verify import require, blocks, det


def params(t):
    require(isinstance(t,int) and t>=0,'nonnegative parameter')
    s=t+1
    r=6*s*(2*s+1)-1
    n=r*(r+1)-1
    a=s*(r+1)
    y,x,z=r+1,2*s*r,(2*s+1)*r
    e=a+y+x
    u=(n+1)//2-e
    require(n%2 and a>=2 and e==a+1+z and u>0,'endpoints')
    return n,a,e,u,y,x,z


def duo(n,end,length):
    div,rem=divmod(n+1,length)
    p,tail=divmod(end,div+1)
    require(not rem and not tail and 0<p<length<=end,'incompatible adjacent pair')
    return [(end-length,end-p-1,end-p),(end-p,end-p,end)]


def rev(n,strip,offset):
    return [(n+offset-r,n-t,n+offset-l) for l,t,r in reversed(strip)]


def marked(a,marks):
    require(len(marks)%2 and tuple(sorted(set(marks)))==marks and
            0<=marks[0] and marks[-1]<a-1,'bad exterior marks')
    p=(0,)+tuple(u+1 for u in marks)+(a,)
    return [p[i:i+3] for i in range(0,len(p)-2,2)]


def free_cells(e,u,marks):
    d=len(marks)//2
    require(len(marks)%2 and tuple(sorted(set(marks)))==marks and
            0<=marks[0] and marks[-1]<u+d,'bad interior marks')
    # Pair positions. The second mark in the last cell is the fixed end.
    bar=marks+(u+d,)
    c=[]
    for j in range(d+1):
        a=e if not j else c[-1][2]
        c.append((a,e+bar[2*j]-j,e+bar[2*j+1]-j))
    return c


def build(t,outer,inner):
    n,a,e,u,y,x,z=params(t)
    l=marked(a,outer)
    c=free_cells(e,u,inner)
    cells=(l+duo(n,a+y,y)+duo(n,e,x)+c+rev(n,c,1)+rev(n,duo(n,e,z),1)+
           rev(n,l,0)+[(n,n,n+1)])
    require([p[0] for p in cells]==[0]+[p[2] for p in cells[:-1]],'endpoints do not join')
    cuts=tuple(p[1] for p in cells)
    ends=tuple(p[2] for p in cells)
    require(cuts[0]>=1 and ends[-1]==n+1 and interlaces(cuts,ends),'chain')
    require(len(cuts)==len(outer)+len(inner)+9,'height')
    return cuts,ends


def invert(t,cuts,ends):
    n,a,e,u,*_=params(t)
    m=ends.index(a)
    i=ends.index(e)+1
    j=ends.index((n+1)//2)
    require(i==m+5 and j>=i,'pinned cell')
    outer=tuple(x-1 for pair in zip(cuts[:m+1],ends[:m+1]) for x in pair)[:-1]
    inner=tuple(x-e+k for k,pair in enumerate(zip(cuts[i:j+1],ends[i:j+1])) for x in pair)[:-1]
    return outer,inner


def unrank(n,k,r):
    require(0<=k<=n and 0<=r<comb(n,k),'rank')
    # Zero-based lexicographic rank, updated by successive binomial ratios.
    v=[]
    c=comb(n,k)
    for j in range(n):
        if not k:break
        yes=c*k//(n-j)
        if r<yes:
            v.append(j)
            c=yes
            k-=1
        else:
            r-=yes
            c-=yes
    require(not k and not r,'rank inversion')
    return tuple(v)


def splits(t,h):
    n,a,e,u,*_=params(t)
    if h<11 or h%2==0 or h>n:return []
    w=(h-11)//2
    result=[]
    for m in range(max(0,w-u+1),min((a-2)//2,w)+1):
        d=w-m
        result.append((m,d,comb(a-1,2*m+1),comb(u+d,2*d+1)))
    return result


def count(t,h):
    return sum(x*y for m,d,x,y in splits(t,h))


def key(t,h,rank):
    require(rank>=1,'rank starts at one')
    n,a,e,u,*_=params(t)
    r=rank-1
    for m,d,l,f in splits(t,h):
        if r>=l*f:
            r-=l*f
            continue
        left,right=divmod(r,f)
        return (unrank(a-1,2*m+1,left),unrank(u+d,2*d+1,right))
    raise ValueError('rank exceeds family')


def recast(b):
    # Input is [B_1,...,B_N]. Form P=sum (-1)^j B_j X^(overline{j+1}).
    # Horner evaluation of P/(X(X+1)) in low-degree-first order.
    n=len(b)
    r=[(-1)**n*b[-1]]
    for j in range(n-1,0,-1):
        r=[(j+1)*r[0]+(-1)**j*b[j-1]]+[x+(j+1)*y for x,y in zip(r,r[1:])]+r[-1:]
    # Keep coefficients of X^2,...,X^(N+1), then reverse the order.
    # Column transformation has determinant (-1)^N.
    return (r[-1:]+[x+y for x,y in zip(reversed(r),reversed(r[:-1]))])


def original(n,w):
    require(len(w)==n and len(set(w))==n,'word set')
    raw=[blocks(z,n+1)[1:] for z in w]
    mat=[recast(r) for r in raw]
    if n<=12:
        require(det(raw)==(-1)**n*det(mat),'column comparison')
    # Sort by support before the cubic step. Track the permutation sign.
    order=sorted(range(n),key=lambda j:max((i for i,v in enumerate(mat[j]) if v),default=-1))
    inv=sum(x>y for j,x in enumerate(order) for y in order[j+1:])
    return (-1)**(n+inv)*det([mat[i] for i in order])


def trial(t,h,rank,direct=False):
    n,a,e,u,*_=params(t)
    outer,inner=key(t,h,rank)
    c,y=build(t,outer,inner)
    require(invert(t,c,y)==(outer,inner),'inverse')
    s=score(n,c,y)
    require(s==-1 and len(c)==h,'signed sum')
    v=dict(t=t,N=n,H=h,ordinal=str(rank),cuts=list(c),heavy=list(y),score=s)
    if direct:
        z=set(c)
        l=tuple(i for i in range(1,n+1) if i not in z)
        w=words(n,1,l,y)
        d=original(n,w)
        g=det(border(n,1,c,y))
        require(abs(d)==abs(g)==1 and any(k%2==0 for k in w),'word determinant')
        v.update(raw=d,border=g)
    return v

def fib(n):
    x,y=0,1
    for _ in range(n):
        x,y=y,x+y
    return x


def compositions(length,strict):
    # Direct first-cell recurrence. No binomial counts or ranking.
    a=[Counter({0:1})]
    for n in range(1,length+1):
        v=Counter()
        for w in range(1+int(strict),n+1):
            for h,m in a[n-w].items():
                v[h+1]+=(w-int(strict))*m
        a.append(v)
    return a[length]


def all_strips(lo,end,strict):
    if lo==end:
        yield ()
        return
    for b in range(lo+1,end+1):
        for cut in range(lo+int(strict),b):
            for tail in all_strips(b,end,strict):
                yield ((lo,cut,b),)+tail


def loose_checks():
    visits=0
    for strict in [False,True]:
        for w in range(1,13 if strict else 10):
            lo=0 if strict else 9
            all_direct=set(all_strips(lo,lo+w,strict))
            by_marks=set()
            for h in range(1,w+1):
                r=w-1 if strict else w+h-1
                for i,marks in enumerate(combinations(range(r),2*h-1)):
                    require(marks==unrank(r,2*h-1,i),'unrank')
                    cell=marked(w,marks) if strict else free_cells(lo,w,marks)
                    by_marks.add(tuple(cell))
                    visits+=1
            require(all_direct==by_marks,'unequal families')
    return visits


def general_checks():
    rng=Random(305)
    for n in range(1,13):
        for _ in range(12):
            w=sorted(rng.sample(range(2**(n+2)),n))
            original(n,w)
            matrix=[[rng.randrange(-8,9) for j in range(n)] for i in range(n)]
            require(det(matrix)==(-1)**n*det([recast(x) for x in matrix]),'column signs')
    for t in range(200):
        n,a,e,u,y,x,z=params(t)
        require(2*t*(2*e+1)<=2*u-2 and n<(e+1)**2,'length comparisons')
        for end,length in ((a+y,y),(e,x),(e,z)):
            first,second=duo(n,end,length)
            k=first[1]
            require((n-k)*(second[2]-second[0])==(k+1)*(first[2]-first[0]),'ratio')
    return 288


def profile_table():
    n,a,e,u,*_=params(0)
    lo,hi=compositions(a,True),compositions(u,False)
    combined=Counter()
    for i,v in lo.items():
        for j,p in hi.items():
            combined[2*(i+j)+7]+=v*p
    require(sum(lo.values())==2**(a-2) and sum(hi.values())==fib(2*u),'independent factors')
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['N','H','q','constructed'])
    for h in range(1,n+1):
        require(count(0,h)==combined[h],('diagonal',h))
        out.writerow([n,h,n-h,combined[h]])
    total=sum(combined.values())
    best=max(combined,key=combined.get)
    require(total==1441926787200863235144634997410920071168,'width 305')
    require(best==91 and combined[best]==144193127389285171678596328710080093774,'height 91')
    return buf.getvalue(),total,best,combined[best]


def tests(write=False):
    if not __debug__:raise RuntimeError('Use Python without -O')
    table,total,peak,top=profile_table()
    small=loose_checks()
    extra=general_checks()
    print('OK ',small,'small marked strips,',extra,'column comparisons and 200 parameter checks.')
    print('OK  N=305 all 305 heights.',total,'constructed, H=91:',top)
    examples=[]
    for h in [11,91,191]:
        n=count(0,h)
        for p in sorted({1,(n+1)//2,n}):
            examples.append(trial(0,h,p,direct=p==(n+1)//2))
    print('OK  Raw B determinants and bordered matrices agree in magnitude at H=11,91,191.')
    ht=count(0,11)
    all_short={build(0,*key(0,11,r)) for r in range(1,ht+1)}
    require(len(all_short)==ht==1411 and all(score(305,c,y)==-1 for c,y in all_short),'short height')
    samples=0
    for h in range(11,192,2):
        if h==11:continue
        n=count(0,h)
        for p in sorted({1,(n+1)//2,n}):
            trial(0,h,p)
            samples+=1
    for t,h in [(1,11),(1,91),(1,1551),(2,13),(3,11)]:
        n=count(t,h)
        for p in sorted({1,(n+1)//2,n}):
            trial(t,h,p)
            samples+=1
    print('OK ',ht,'keys for (305,11) and',samples,'other score and decoding checks.')
    report=dict(total=total,peak=peak,lower=top,small=small,columns=extra,samples=samples,examples=examples)
    for file,data in [('golden-heights.csv',table),('golden-witnesses.json',json.dumps(report,indent=2,sort_keys=True)+'\n')]:
        fn=DATA/file
        if write:fn.write_bytes(data.encode('ascii'))
        require(fn.read_bytes()==data.encode('ascii'),file)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    tests(cli.parse_args().write)
