"""Verify the signed census and finite instances of the density proof.

No compilation is needed for the default test. --native also builds
the two independent complete counters in a temporary directory.
"""
from collections import Counter
from itertools import accumulate
from math import comb
from pathlib import Path
import argparse
import csv
import io
import os
import subprocess
import tempfile
from shift import chains
from shift_raw import DATA, score, interlaces, initial
from verify import require

HERE = Path(__file__).resolve().parent
TABLE = DATA/'shift-counts.csv'


def direct(n):
    """Visit each complete nonempty key exactly once, with no score pruning."""
    z = [(-1)**i*comb(n,i) for i in range(n+1)]
    visited = [0]*(n+1)
    freq = Counter()

    def extend(a,h,v):
        if h:
            visited[h] += 1
            if v in (-1,1):
                freq[h,v] += 1
        for b in range(a+1,n+2):
            for t in range(max(a,1),b):
                extend(b,h+1,v+(b-a)*z[t])

    extend(0,0,0)
    require(visited[1:]==[comb(n+h,2*h) for h in range(1,n+1)],'chain count')
    return sum(visited),freq


def errors(n,t,y):
    """Subtract a full signed Pascal row and compute the correction twice."""
    z = [(-1)**j*comb(n,j) for j in range(n+1)]
    e = [-1]*(n+1)
    val = 0
    for i,(a,b,u) in enumerate(zip((0,)+y,y,t)):
        e[u] += b-a
        cell = (b-a)*z[u]-sum(z[a:b])
        if i>0 and b-a==1:
            require(cell==0,'undisturbed cell')
        if i>0 and b-a==2:
            require(cell==(-1)**u * comb(n+1,a+1),'two-point cell')
        val += cell
    val -= sum(z[y[-1]:])
    require(val==score(n,t,y)==sum(u*v for u,v in zip(e,z)),'defect sum')
    d = 2*(n-len(t))+3
    require(sum(map(abs,e))<d,'defect budget')
    if 2*d<n:
        folded = [e[j]+(-1)**n*e[n-j] for j in range(d+1)]
        for sign in (-1,1):
            require(folded[0]!=sign or any(folded[1:]),'forced small coefficient')
    return val


def coordinates(n,t,y):
    s = (t[0]-1,)+tuple(u-v for u,v in zip(t[1:],y))
    x = tuple(z for pair in zip(s,(v-u-1 for u,v in zip(t,y))) for z in pair)
    return x+(n+1-y[-1],)


def recover(n,x):
    require(min(x)>=0 and 2*(n-sum(x))+1==len(x),'slack budget')
    w = tuple(accumulate(x))
    t = tuple(1+i+w[2*i] for i in range(len(x)//2))
    y = tuple(2+i+w[2*i+1] for i in range(len(x)//2))
    require(interlaces(t,y) and y[-1]<=n+1,'recovered chain')
    return t,y


def shrink(n,t,y):
    """Greedy selection, followed by endpoint translation on each run."""
    selected = []
    c = [comb(n,v) for v in t]
    for i in sorted(range(len(t)),key=lambda j:-c[j]):
        if not selected or c[selected[-1]]>4*(n+1)*c[i]:
            selected.append(i)
    selected.sort()
    g = [b-a for a,b in zip((0,)+y,y)]
    v = list(y)
    for i,k in zip(selected,selected[1:]+[len(y)]):
        d = min(v[j]-t[j]-1 for j in range(i,k))
        for j in range(i,k):
            v[j] -= d
        require(any(v[j]==t[j]+1 for j in range(i,k)),'missing forced zero')
    require(interlaces(t,tuple(v)),'translation left the domain')
    for i,(a,b) in enumerate(zip([0]+v,v)):
        require(i in selected or b-a==g[i],'lost length')
    return tuple(v)


def delete_singles(n,t,y):
    x = list(coordinates(n,t,y))
    # Delete up to three ordinary singleton defects and restore them from
    # ranks, binomial indices and orientations, without retaining their cells.
    occ = [i for i in range(1,len(t)) if x[2*i]+x[2*i+1]]
    erased = {}
    for rank,i in enumerate(occ):
        if len(erased)<3 and x[2*i]+x[2*i+1]==1:
            erased[rank] = (y[i-1]+1,x[2*i])
            x[2*i] = x[2*i+1] = 0
    residual = iter([x[2*i]+x[2*i+1] for i in range(1,len(t)) if x[2*i]+x[2*i+1]])
    prior = x[0]+x[1]
    for rank in range(len(occ)):
        if rank not in erased:
            prior += next(residual)
            continue
        j,bit = erased[rank]
        i = j-2-prior
        require(1<=i<len(t) and x[2*i]==x[2*i+1]==0,'restored index')
        x[2*i],x[2*i+1] = bit,1-bit
        prior += 1
    require(recover(n,x)==(t,y),'singleton deletion inverse')


def models():
    total = 0
    for n in range(1,12):
        for h in range(1,n+1):
            seen = set()
            for t,y in chains(n,h):
                total += 1
                value = errors(n,t,y)
                require(recover(n,coordinates(n,t,y))==(t,y),'stars and bars')
                v = shrink(n,t,y)
                key = t,v,value
                require(key not in seen,'lossy endpoint code')
                seen.add(key)
                delete_singles(n,t,y)
            require(len(seen)==comb(n+h,2*h),'all keys')
    return total


def native(cpp='g++',rust='rustc'):
    cases = [('cpp',[cpp,'-std=c++17','-O3','-Wall','-Wextra','-pedantic','-Werror']),
             ('rs',[rust,'--edition=2021','-O','-C','overflow-checks=yes','-D','warnings'])]
    with tempfile.TemporaryDirectory() as d:
        for lang,compiler in cases:
            exe = Path(d)/('counter-'+lang+('.exe' if os.name=='nt' else ''))
            subprocess.run(compiler+[str(HERE/('shift.'+lang)),'-o',str(exe)],check=True)
            data = subprocess.run([str(exe)],stdout=subprocess.PIPE,check=True).stdout
            require(data.replace(b'\r\n',b'\n')==TABLE.read_bytes(),lang+' signed census')
            print('OK ',lang,'all signed counts through N=32, ignoring CRLF conventions.')


def check():
    rows = list(csv.reader(io.StringIO(TABLE.read_text(encoding='ascii'))))
    require(rows.pop(0)==['N','H','q','minus','plus','added'],'header')
    require(len(rows)==528,'all profiles')
    total = added = visits = 0
    f,g = 0,1
    for n in range(1,33):
        f,g = f+g,f+2*g
        subtotal = 0
        if n<=16:
            v,freq = direct(n)
            visits += v
        for h in range(1,n+1):
            m,k,q,a,b,amount = map(int,rows.pop(0))
            require((m,k,q)==(n,h,n-h) and 0<=min(a,b) and a+b==amount,'row')
            if n<=16:
                require((a,b)==(freq[h,-1],freq[h,1]),'direct scores')
            if h<=3:
                require(amount==int((n,h)==(6,3)),'heavy boundary')
            if q<=1:
                require(not amount,'light boundary')
            for s in range(2,1+n//6):
                if n==6*s+5 and 7<=h<2*s+7 and h%2:
                    require(amount>=(s-1)*comb(2*s-1,h-6),'family lower bound')
            size = comb(n+h,2*h)
            subtotal += size
            require(amount<=size and initial(n,h)>=1,'denominators')
            added += amount
        require(subtotal==g-1,'Fibonacci sum')
        total += subtotal
    require(added==75505 and total==27777890035255,'signed census totals')
    print('OK ',total,'keys accounted for,',added,'arrivals, 528 profiles through N=32.')
    print('OK ',visits,'direct chain visits through N=16.')
    print('OK ',models(),'checks of both encodings, boundary defects and the score through N=11.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--native',action='store_true',help='build and run C++17 and Rust 2021')
    args = cli.parse_args()
    check()
    if args.native:
        native()
