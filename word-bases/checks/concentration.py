"""Finite tests for the concentration proof, using only exact arithmetic.

These check the encoding and finite probability inequalities. They do not
replace the proof of the limiting assertions or the external dimension theorem.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
import csv
from io import StringIO
from shift import chains
from shift_raw import DATA, score
from golden import all_strips, fib
from verify import require


def dig(cells,n):
    d=[0]*n
    for a,t,b in cells:
        require(0<=a<=t<b<=n and not d[t],'digits')
        d[t]=b-a
    return tuple(d)


def seams(n,L):
    m=(n+1)//(2*L)
    # Endpoint partition in both directions. A central block may be empty.
    return sorted({v for j in range(m+1) for v in (j*L,n+1-j*L)})


def pad(n,L,t,y):
    points=seams(n,L)
    cells=tuple(zip((0,)+y,t,y))
    saved=tuple(c for c in cells if any(c[0]<v<c[2] for v in points))
    keep=[c for c in cells if c not in saved]
    free=[]
    for u,v in zip(points,points[1:]):
        left=u
        for a,x,b in keep:
            if u<=a<v:
                if a>left:free.append((left,left,a))
                free.append((a,x,b))
                left=b
        if left<v:free.append((left,left,v))
    return y[-1],saved,tuple(free)


def unpad(n,L,record):
    end,saved,full=record
    # A block can contain both saved cells and holes. Retain a cell
    # exactly when it meets neither the saved intervals nor the tail.
    prev=0
    for a,t,b in full:
        require(prev==a<=t<b and not any(a<i<b for i in seams(n,L)),'padded partition')
        prev=b
    require(prev==n+1,'padded end')
    keep=[c for c in full if c[0]<end and all(c[2]<=a or b<=c[0] for a,t,b in saved)]
    return tuple(sorted(tuple(keep)+saved))


def padding_tests():
    visits=0
    for n in range(1,12):
        for L in (2,4,6):
            for h in range(1,n+1):
                for t,y in chains(n,h):
                    record=pad(n,L,t,y)
                    end,c,full=record
                    require(unpad(n,L,record)==tuple(zip((0,)+y,t,y)),'recover')
                    require(len(c)<=(n+1)//L and abs(len(full)-h)<=2*((n+1)//L)+1,'height cost')
                    f=dig(full,n+1)
                    z=[(-1)**j*comb(n,j) for j in range(n+1)]
                    direct=sum(x*y0 for x,y0 in zip(z,f))
                    folded=sum(z[j]*(f[j]+(-1)**n*f[n-j]) for j in range((n+1)//2))
                    if n%2==0:folded+=f[n//2]*z[n//2]
                    removed=sum((b-a)*z[t0] for a,t0,b in c)
                    inserted=sum((b-a)*z[t0] for a,t0,b in full if a>=end or any(l<=a<r for l,_,r in c))
                    require(direct==folded==score(n,t,y)-removed+inserted,'record correction')
                    visits+=1
    return visits


def zlen(L,y):
    if not L:return F(1)
    a,b=F(0),F(y)
    for _ in range(1,L):
        a,b=b,(2+y)*b-a
    return b


def block(L):
    w={dig(s,L):len(s) for s in all_strips(0,L,False)}
    require(len(w)==fib(2*L),'digit injectivity')
    return w


def pairs(L,sign):
    words=block(L)
    out={}
    for a,h in words.items():
        for b,g in words.items():
            d=tuple(i+sign*j for i,j in zip(reversed(a),reversed(b)))
            out.setdefault(d,Counter())[h+g]+=1
    return out


def mass_table():
    buf=StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['length','sign','tilt','strips','vectors','max_weight','bound','total_weight'])
    count=0
    for L,sign in product((2,4,6),(-1,1)):
        digits=pairs(L,sign)
        for y in (F(1,3),F(1,2),F(1),F(2),F(3)):
            v={d:sum(k*y**h for h,k in profile.items()) for d,profile in digits.items()}
            total=zlen(L,y)**2
            high=zlen(L,y*y)
            require(sum(v.values())==total and max(v.values())<=high,'weighted atom')
            if sign==-1:require(v[(0,)*L]==high,'diagonal')
            out.writerow([L,sign,y,fib(2*L),len(digits),max(v.values()),high,total])
            count+=1
    return count,buf.getvalue()


def maximal(a,r):
    # Maximum mass of a closed interval of radius r.
    pts=sorted(a.items())
    lo=t=best=0
    for x,m in pts:
        t+=m
        while x-pts[lo][0]>2*r:
            t-=pts[lo][1]
            lo+=1
        best=max(t,best)
    return best


def poly_tests():
    cases=0
    # In base -11 the first differing coefficient dominates for L=2.
    for sign in (-1,1):
        dig2=pairs(2,sign)
        for k in range(1,5):
            vals=set()
            for ds in product(dig2,repeat=k):
                v=0
                for d in ds:
                    for a in d:v=-11*v+a
                require(v not in vals,'separated translation')
                vals.add(v)
            cases+=len(vals)
    return cases


def cylinder_tests():
    # Compute a full folded distribution and the product of conditional
    # branching bounds independently. Retain multiplicity of coincident sums.
    visits=0
    for sign in (-1,1):
        d=pairs(2,sign)
        for n in ([23,31,41] if sign==-1 else [24,32,42]):
            for y in (1,2):
                mass={v:sum(y**h*c for h,c in hts.items()) for v,hts in d.items()}
                state=Counter({0:1})
                scores=[]
                j=n//2-2
                for i in range(4):
                    cur=Counter()
                    for (a,b),p in mass.items():
                        cur[comb(n,j)*a-comb(n,j-1)*b]+=p
                    state=Counter({
                        v:sum(t*state.get(v-u,0) for u,t in cur.items())
                        for v in {x+u for x in state for u in cur}})
                    scores.append((j,cur))
                    j-=2
                require(sum(state.values())==zlen(2,F(y))**8,'total mass')
                for width in (0,1,comb(n,n//4),2**n):
                    cap=1
                    for j,c in scores:
                        rho=F(j,n-j+1)
                        tail=4*comb(n,j)*rho**2/(1-rho)
                        cap*=maximal(c,width+tail)
                    require(maximal(state,width)<=cap,'finite product')
                    visits+=1
    return visits


def window_tests():
    # Odd N, two independent halves. Different bins can also contribute.
    visits=0
    for h in range(2,10):
        n=2*h-1
        left=[s for s in all_strips(0,h,False) if s[0][1]>0]
        require(len(left)==fib(2*h-2),'open first cut')
        z=[(-1)**j*comb(n,j) for j in range(h)]
        v=Counter(sum((b-a)*z[t] for a,t,b in s) for s in left)
        for w in (1,comb(n,h//2),2**n):
            bins=Counter()
            for t,k in v.items():bins[t//w]+=k
            lower=sum(k*k for k in bins.values())
            near=sum(k*r for t,k in v.items() for s,r in v.items() if abs(s-t)<=w)
            require(near>=lower and lower*len(bins)>=len(left)**2,'central pairs')
            visits+=1
    return visits



def jac(n):
    return ((1 << (n+1))+(-1)**n)//3


def residuals(n,a):
    # State just before position zero. The last endpoint a may lie to
    # the left of zero, at zero, or in the remaining strip.
    if n==0:
        if not a:yield ()
        return
    for w in range(n-a+1):
        if w and not a<=0<a+w:continue
        for v in residuals(n-1,a+w-1):
            yield (w,)+v


def jac_tests():
    buf=StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['length','strips','ordered_pairs','sum_vectors','maximum','maximizers'])
    samples=0
    for L in range(0,8):
        v={dig(s,L) for s in all_strips(0,L,False)}
        require(v==set(residuals(L,0)),'walk vs cells')
        hist=Counter(tuple(x+y for x,y in zip(a,b)) for a in v for b in v)
        peak=max(hist.values())
        best=[s for s,val in hist.items() if val==peak]
        require(peak==jac(L) and best==[(2,)*L],'unique maximum')
        out.writerow([L,len(v),len(v)**2,len(hist),peak,len(best)])
    for L in range(6):
        starts={a:list(residuals(L,a)) for a in range(-3,L+1)}
        for a,b in product(starts,repeat=2):
            hist=Counter(tuple(x+y for x,y in zip(r,s)) for r in starts[a] for s in starts[b])
            m=max(hist.values(),default=0)
            require(m<=jac(L-max(0,a,b)),'advance')
            if not L%2 and a!=b:require(m<jac(L),'strict even')
            samples+=1
    for L in range(75):
        cs=[sum(jac(L-max(p,d-p)) for p in range(d+1) if max(p,d-p)<=L)
            for d in range(2*L+5)]
        for d in range(len(cs)-1):
            r=(d+1)//2
            require(cs[d+1]+(jac(L-r) if r<=L else 0)==
                    cs[d]+2*(jac(L-d-1) if d<L else 0),'budget identity')
        if L>=1:require(cs[2]==jac(L) and max(cs[3:])<cs[2],'budget maximum')
    return samples,buf.getvalue()


def tests(write=False):
    if not __debug__:raise RuntimeError('Use Python without -O')
    print('OK ',padding_tests(),'exact padding, decoding and signed score corrections.')
    count,txt=mass_table()
    print('OK ',count,'folded block distributions with five rational weights.')
    print('OK ',poly_tests(),'separated translations at inverse ratio 11.')
    print('OK ',cylinder_tests(),'finite conditional products,',window_tests(),'odd centered windows.')
    n,jacobian=jac_tests()
    print('OK  Unique maxima through L=7,',n,'continuation states and 75 budget rows.')
    target=DATA/'concentration-fibers.csv'
    if write:target.write_bytes(jacobian.encode('ascii'))
    require(target.read_bytes()==jacobian.encode('ascii'),'fiber table')
    path=DATA/'concentration-blocks.csv'
    if write:path.write_bytes(txt.encode('ascii'))
    require(path.read_bytes()==txt.encode('ascii'),'block table')


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    tests(cli.parse_args().write)
