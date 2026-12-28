"""Check the dyadic estimates and a finite, elementary concentration bound.

Python 3.10+, standard library. The integer certificate uses neither a
floating point approximation nor the measure-theoretic concentration theorem.
"""
import argparse
import csv
from io import StringIO
from itertools import combinations, product
from math import comb, prod
from shift_raw import DATA
from golden import all_strips, fib
from verify import require

# Right edge / 10^4, code growth bound / 10^4. D marks the dimer code.
BANDS = [
    (108,90,10552),(72,133,10748),(48,196,11005),
    (32,285,11340),(21,415,11785),(14,585,12321),
    (9,826,13035),(6,1094,13803),(4,1390,14656),
    (3,1603,15290),(2,1885,16181),(1,2265,17549),
    (0,2763,20000),('D',3333,22857),('F',10000,26181)]
DEN = 10000


def lg(x):
    require(x>=0,'log domain')
    return max(0,x.bit_length()-1)


def iterate(b,k):
    a=4*k*k*(2*b+1)
    return a*(2*a).bit_length()


def bits_table():
    buf=StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['Q','D','steps','bit_length','lg_lg_cutoff_minus_one','bound'])
    for q in range(8):
        b=2*q+3
        w=lg(b)+1
        k=2*(b+1)
        for i in range(b+1):
            require((k << (i+2*w+10)) <= 1 << ((4*w+20)<<i),'radius invariant')
            if i<b:k=iterate(b,k)
        cutoff=max(k,2*b*(b+1))
        bound=b+lg(4*lg(b)+24)
        require(lg(lg(cutoff-1))<=bound,'dyadic test')
        if not q:require(cutoff==483021513361691408911564800,'cutoff 0')
        out.writerow([q,b,b,cutoff.bit_length(),lg(lg(cutoff-1)),bound])
    return buf.getvalue()


def primitive_tests():
    # Exhaust the coefficient box {-2,-1,1,2} with two to five terms.
    # Require every proper nonempty zero subsum to be absent.
    counts=[0]*6
    for n in range(2,27):
        c=[comb(n,i) for i in range(n//2+1)]
        for k in range(2,min(len(c),5)+1):
            for inds in combinations(range(len(c)),k):
                # Fix the sign of the leading coefficient. Eliminate it.
                top=c[inds[-1]]
                for co in product((-2,-1,1,2),repeat=k-1):
                    terms=[a*c[i] for a,i in zip(co,inds)]
                    val=-sum(terms)
                    if val not in (top,2*top):continue
                    subs={0}
                    for v in terms:
                        if -v in subs:break
                        subs |= {z+v for z in subs}
                    else:
                        counts[k]+=1
                        b=sum(map(abs,co))+val//top
                        require(n+1<=(b+1)*inds[-1],'top')
                        for j,(v,u) in enumerate(zip(inds,inds[1:])):
                            h=inds[j+1:]
                            p=prod(comb(i,u) for i in h)
                            s=sum(terms[j+1:])+val
                            require(s and p*s%c[u]==0 and c[u]<=p*b*c[v],'jump')
                            if b<=n+2:
                                m=inds[-1]
                                require(comb(2*m,u)<=(2*m+2)*p*comb(2*m,v),'reduced row')
    require(min(counts[2:])>0,'primitive coverage')
    return counts[2:]


def band_check(rows):
    d=DEN
    prev=0
    power=1
    buf=StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(['type','left_10000','right_10000','beta_10000'])
    for p,a,b in rows:
        require(0<=prev<a<=d<b,'band order')
        r=d-a
        if isinstance(p,int) and p>=0:
            require(2*r>(p+3)*a and r*r-(p+3)*r*a+(p+1)*a*a>0,'separation')
            require((b-d)**2*b**p >= d**(p+2),'marker weight')
        else:
            require(p in ('D','F'),'band type')
            if p=='D':require(r>2*a,'dimer ratio')
            v=(2*d*d if p=='D' else 0)
            require(d*b**3 <= (b-d)**2*(b*b+v),'residual weight')
        out.writerow([p,prev,a,b])
        power *= b**(a-prev)
        prev=a
    require(prev==d and rows[-1][0]=='F','end')
    require(22296**d<power<22297**d,'product interval')
    return buf.getvalue()


def clipped(strip,p):
    marks=[]
    residual=[]
    for a,t,b in strip:
        e=max(t-a-p,0)
        if e:marks.append((a,t))
        residual.extend((j,j,j+1) for j in range(a,a+e))
        residual.append((a+e,t,b))
    return tuple(marks),tuple(residual)


def unclip(marks,strip,p):
    # Undo each truncation. The intervals [a,t] are disjoint.
    changes={a:(t-p,t) for a,t in marks}
    out=[]
    j=0
    while j<len(strip):
        a,t,b=strip[j]
        if a in changes:
            end,cut=changes[a]
            j+=end-a
            require(strip[j][:2]==(end,cut),'bad clipping tag')
            t,b=cut,strip[j][2]
        out.append((a,t,b))
        j+=1
    return tuple(out)


def dimer(strip):
    return tuple(c for c in strip if c[2]-c[0]!=2)


def tally(strip,z):
    return sum((b-a)*z[t] for a,t,b in strip)


def strip_tests():
    # Take the smallest N allowed by the band edge with the final cut
    # at position w-1. Also test a short interval away from zero.
    tests=0
    for p,a,_ in BANDS[-9:-1]:
        for lo,w in [(0,11),(7,8)]:
            end=lo+w
            n=((end-1)*DEN+a-1)//a
            z=[(-1)**j*comb(n,j) for j in range(end)]
            seen=set()
            unique={}
            for strip in all_strips(lo,end,False):
                s=tally(strip,z)
                if p=='D':
                    labels=dimer(strip)
                    diff=sum((-1)**t*comb(n+1,l+1) for l,t,r in strip if r-l==2)
                    base=sum(z[lo:end])+sum((b-l)*z[t]-sum(z[l:b]) for l,t,b in labels)
                    require(base+diff==s,'dimer telescoping')
                else:
                    labels,residual=clipped(strip,p)
                    require(all(t-l<=p for l,t,r in residual),'reach')
                    require(unclip(labels,residual,p)==strip,'left inverse')
                    adjust=sum((t-l-p)*z[t]-sum(z[l:t-p]) for l,t in labels)
                    x=tally(residual,z)
                    require(s==x+adjust,'known correction')
                    require(unique.setdefault(x,residual)==residual,'residual collision')
                v=labels,s
                require(v not in seen,'code collision')
                seen.add(v)
                tests+=1
            require(len(seen)==fib(2*w),'strip census')
    return tests


def tests(write=False):
    if not __debug__:raise RuntimeError('Use Python without -O')
    bits=bits_table()
    print('OK  Exact cutoff bit lengths for Q=0..7, including every intermediate bound.')
    counts=primitive_tests()
    print('OK  Primitive relations, 2..5 terms:',*counts)
    b=band_check(BANDS)
    print('OK  All',len(BANDS),'bands, 2.2296 < elementary rate certificate < 2.2297.')
    print('OK ',strip_tests(),'labeled strips, all injective at fixed score.')
    for name,txt in [('sparse-bits.csv',bits),('sparse-bands.csv',b)]:
        path=DATA/name
        if write:path.write_bytes(txt.encode('ascii'))
        require(path.read_bytes()==txt.encode('ascii'),name)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    tests(cli.parse_args().write)
