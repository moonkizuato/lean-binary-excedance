"""Exact frequency, rank, selection and rational distribution tests.

The core counting formulas use only integer arithmetic. A rank starts at
one. Lengths below START do not contribute. Distribution queries walk
through cells, using a binary search on each monotone progression.
The default command compares both evidence tables. --write refreshes them.
"""
import argparse
import csv
import io
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import gap_switches as old

START = 675_000_001
BASE = START-1
FIRST = 20002
ANCHOR = (FIRST-1)**2
SHIFT = 27*ANCHOR
MAX = 10**200
CDF_LIMIT = 10**10
EVIDENCE = Path(__file__).resolve().parents[1]/'evidence'
TABLE = EVIDENCE/'early-frequency.csv'
DISTRIBUTION = EVIDENCE/'early-distribution.csv'
# Signed correction. The Lean list is shifted up by three.
E = (
    0,-1,-1,-3,-1,-1,0,2,2,3,2,2,3,2,2,3,
    5,5,6,5,5,6,8,8,6,5,5,6,5,5,3,2,
    2,0,-1,-1,0,2,2,3,2,2,0,2,2,0,-1,-1,
)
LENGTHS = (
    START,675023748,675023749,675054001,675063748,675063749,675091252,
    675091253,675131255,700000000,10**9,10**10,10**12-1,10**12,10**12+1,
    5063170598826,10**15,10**18,10**30,10**45,10**60,10**100,10**150,10**200,
)


def check(ok, message):
    if not ok:
        raise ValueError(message)


def natural(x, lower=0, upper=None):
    check(type(x) is int and lower<=x and (upper is None or x<=upper),
          'integer outside the allowed range')


def width(n):
    return (57+isqrt(1728*n+1305))//54


def left(d):
    return (27*d*d-105*d+31)//48


def right(d):
    return (27*d*d-73*d+17)//48


def cap(d):
    return (27*d*d-57*d+17)//16


def prefix(k):
    natural(k,FIRST-1)
    t=k*k+E[k%48]-ANCHOR
    check(t>=0 and t%3==0,'nonintegral prefix')
    return t//3


def count(n):
    natural(n)
    if n<START:
        return 0
    k=width(n)
    d=k+1
    return prefix(k)+max(0,(n-d)//3-left(d))


def interval(a,b):
    natural(a)
    natural(b,a)
    return count(b)-(count(a-1) if a else 0)


def select(r):
    natural(r,1)
    t=3*r+ANCHOR
    j=isqrt(t)
    d=j+(j*j+E[j%48]<t)
    i=r-prefix(d-1)
    check(1<=i<=right(d)-left(d),'rank bracket')
    return d+3*(left(d)+i)


def delta(n):
    natural(n,START)
    return 81*count(n)-16*n+SHIFT


def scaled(n,places=10):
    """Return the floor of Y times a decimal grid."""
    natural(places,0,600)
    t=delta(n)*10**places
    return isqrt((27*t*t)//(16*n))


def display(n,places=10):
    v=scaled(n,places)
    a,b=divmod(v,10**places)
    return str(a)+('.'+str(b).zfill(places) if places else '')


def cell(d):
    natural(d,FIRST)
    A=27*d*d-105*d+31
    B=27*d*d-73*d+17
    turn=d+3*(A//48)+2
    last=d+3*(B//48)
    size=(last-turn+2)//3
    low=35*d-36+A%48+27*E[(d-1)%48]
    high=57*d-17+B%48+27*E[d%48]
    return max(START,cap(d-1)+1),turn,last,cap(d),size,low,high


def independent(n):
    """Scan the original two inequalities without a width, a prefix or E."""
    total=0
    d=20001
    while True:
        a=(27*d*d-89*d+31)//16+1
        if a>n:
            return total
        a=max(a,START)
        a+=(d-a)%3
        b=min(n,(27*d*d-57*d+17)//16)
        total+=max(0,1+(b-a)//3)
        d+=1


def previous_rank(r):
    """Independent inverse by bisection of the counting function."""
    natural(r,1)
    a,b=BASE,START+8*r+100000
    while count(b)<r:
        b*=2
    while b-a>1:
        m=(a+b)//2
        if count(m)<r:
            a=m
        else:
            b=m
    return b


def certificate(n):
    natural(n,START,MAX)
    k=width(n)
    d=k+1
    a,b,t,c,w,L,U=cell(d)
    m=count(n)
    i=m-count(n-1)
    p,s=old.indices(n)
    check(s-p==i==int(old.block(n,d)),'disagreement with the endpoint gaps')
    check(a<=n<=c and a<=b<t<=c<=t+2,'cell order')
    check(c>=n>cap(k) and t==b+3*w-2,'cell width')
    check(i==int(b<n<=t and (n-b)%3==1),'incorrect residue')
    check(m==prefix(k)+max(0,(n-b+2)//3),'rank in cell')
    q=delta(n)
    check(q==L+16*(b-n)+81*max(0,(n-b+2)//3),'piecewise discrepancy')
    check((q==L)==(n==b) and (q==U)==(n==t) and L<=q<=U,'cell extrema')
    check(35*d-74<=L<=35*d+223 and 57*d-57<=U<=57*d+244,'periodic envelope')
    previous=select(m) if m else 0
    following=select(m+1)
    check(previous<=n<following and (previous==n)==bool(i),'selection bracket')
    check(count(following-1)==m and count(following)==m+1,'next rank')
    check(-20*d<=81*m-16*(n-BASE)<=58*d,'eligible sample error')
    return n,d,m,i,q,display(n,12),previous,following


def table():
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['n','d','count','early','delta','Y_floor12','at_or_before','after'])
    for n in LENGTHS:
        w.writerow(certificate(n))
    return out.getvalue()

def cut(n,q,jump,drift,length,x):
    """Count values below the rational threshold on a monotone run."""
    P=27*x.denominator**2
    Q0=16*(35*x.denominator+22*x.numerator)**2
    lo,hi=0,length
    descending=drift<0
    while lo<hi:
        m=(lo+hi)//2
        hit=P*(q+m*drift)**2<=Q0*(n+m*jump)
        if hit!=descending:
            lo=m+1
        else:
            hi=m
    return length-lo if descending else lo


def distribution(n,x):
    """All, marked and unmarked counts with Y <= 35+22*x."""
    natural(n,START,CDF_LIMIT)
    check(isinstance(x,(int,Q)) and 0<=x<=1,'expected a rational threshold in [0,1]')
    all_hits=early_hits=0
    for d in range(FIRST,width(n)+2):
        a,b,t,c,w,L,U=cell(d)
        end=min(n,c)
        fall=cut(a,L+16*(b-a),1,-16,min(b,end)-a+1,x)
        rise=marked=0
        for offset in (1,2,3):
            first=b+offset
            length=max(0,(end-first)//3+1)
            hits=cut(first,L+81-16*offset,3,33,length,x)
            rise+=hits
            if offset==1:
                marked=hits
                check(length<=w,'bad progression')
        if end==c:
            check(abs(marked-x*w)<=15,'marked discrepancy')
            if d>FIRST:
                check(abs(fall-x*(b-a+1))<=30 and abs(rise-x*(c-b))<=42,
                      'error on half of a cell')
        all_hits+=fall+rise
        early_hits+=marked
    misses=all_hits-early_hits
    size=n-BASE
    m=count(n)
    d=width(n)+1
    check(0<=early_hits<=m and 0<=misses<=size-m,'invalid CDF')
    check(abs(all_hits-x*size)<=76*d,'unconditional discrepancy')
    check(abs(early_hits-x*m)<=16*d and abs(misses-x*(size-m))<=92*d,'two subsamples')
    check(abs(early_hits-Q(16,81)*x*size)<=17*d and
          abs(misses-Q(65,81)*x*size)<=93*d,'joint error')
    return all_hits,early_hits,misses


def cdf_table(n=10**9,steps=16):
    natural(steps,1,64)
    out=io.StringIO()
    w=csv.writer(out,lineterminator='\n')
    w.writerow(['n','x','total','early','other','below','early_below','other_below'])
    for i in range(steps+1):
        x=Q(i,steps)
        a,b,c=distribution(n,x)
        m=count(n)
        w.writerow([n,str(x),n-BASE,m,n-BASE-m,a,b,c])
    return out.getvalue()


def check_period():
    check(len(E)==48 and E[20001%48]==0,'table anchor')
    check(not any(all(E[i]==E[(i+p)%48] for i in range(48)) for p in range(1,48)),
          'a smaller period exists')
    lows,highs=[],[]
    for d in range(FIRST,FIRST+48):
        a,b,t,c,w,L,U=cell(d)
        check(3*w==2*d-1+E[d%48]-E[(d-1)%48],'telescoping')
        check(prefix(d)==prefix(d-1)+w,'prefix')
        check(3*w+3>=2*d>=3*w-1 and right(d+48)-left(d+48)==w+32,'block length')
        check(delta(b)==L and delta(t)==U,'attained values')
        check(delta(a)+39<=U and delta(c)>=L,'ends of cell')
        lows.append(L-35*d)
        highs.append(U-57*d)
    return min(lows),max(lows),min(highs),max(highs)


def check_boundaries():
    ns={START,MAX}
    labels=list(range(FIRST,FIRST+96))+[
        10**k+j for k in (6,12,21,32,51,78,99) for j in range(48)]
    for d in labels:
        a,b,t,c,w,L,U=cell(d)
        for n in (a,b,t,c):
            ns.update(j for j in range(n-3,n+4) if START<=j<=MAX)
        for j in (1,w//2,w):
            n=d+3*(left(d)+j)
            check(delta(n)==L+33*j+32==delta(n-1)+65,'marked jump')
            check(select(prefix(d-1)+j)==n,'rank within block')
        for x in (Q(0),Q(1,5),Q(1,2),Q(1)):
            n=d+3*(left(d)+max(1,int(x*w)))
            for m in (n-1,n):
                # |delta - (35+22x)*radius| <= 470, with both signs squared safely.
                y=delta(m)
                test=(35+22*x)**2*Q(16*m,27)
                check((y-470)**2<=test<=(y+470)**2,'paired approximation')
    for n in sorted(ns):
        certificate(n)
    return len(labels),len(ns)


def check_ranks():
    rs=set(range(1,2001))
    for d in range(FIRST,FIRST+96):
        rs.update(prefix(d)+j for j in range(-3,4))
    for e in (5,9,12,30,50,100,150,198):
        rs.update(10**e+j for j in (-2,-1,0,1,2))
    for r in sorted(rs):
        n=select(r)
        check(count(n-1)+1==r==count(n),'rank inversion')
        check(old.indices(n)[1]-old.indices(n)[0]==1,'unmarked selection')
        if r%101==0 or r>=10**9:
            check(previous_rank(r)==n,'inverse by bisection')
    return len(rs)


def check_cdf():
    # Aggregate the endpoint differences directly, with no cell formula.
    horizon=START+210000
    flags=[Q(j,8) for j in range(9)]
    sizes=[0]*9
    marked=[0]*9
    m=0
    thresholds=[(27*x.denominator**2,16*(35*x.denominator+22*x.numerator)**2) for x in flags]
    endpoints={START,START+7,675023749,675063748,675091253,horizon}
    for n in range(START,horizon+1):
        a,b=old.indices(n)
        m+=b-a
        check(m==count(n),'direct tally')
        y=(81*m-16*n+SHIFT)**2
        for j,(u,v) in enumerate(thresholds):
            if u*y<=v*n:
                sizes[j]+=1
                marked[j]+=b-a
        if n in endpoints:
            for i,x in enumerate(flags):
                check(distribution(n,x)==(sizes[i],marked[i],sizes[i]-marked[i]),'CDF mismatch')
    return horizon-START+1,len(endpoints)*len(flags)

def report(n):
    n,d,m,mark,y,v,before,after=certificate(n)
    a,b,t,c,w,L,U=cell(d)
    print('Length, eligible lengths, early changes',n,n-BASE,m)
    print('Exact proportion',Q(m,n-BASE))
    print('Early change here',mark)
    print('Last change length through n',before or 'none')
    print('Next change length',after)
    print('Label, first and last change in cell, size',d,b+1,t,w)
    print('Centered discrepancy, normalized floor at twelve digits',y,v)


def run(write=False):
    print('Periodic offsets, minimum and maximum',*check_period())
    print('Cells and boundary probes',*check_boundaries())
    print('Positive ranks',check_ranks())
    print('Direct lengths and distribution comparisons',*check_cdf())
    for n in (10**9,10**12):
        t=independent(n)
        check(t==count(n),'independent block sum')
        print('Direct block sum through',n,t)
    for path,data in ((TABLE,table()),(DISTRIBUTION,cdf_table())):
        content=data.encode('ascii')
        if write:
            path.write_bytes(content)
        check(path.read_bytes()==content,'stored table differs')
        print('Table',path.name,len(data.splitlines())-1)
    for n in (10**12,10**12+1):
        report(n)
    print('Selected length at rank',10**12,select(10**12))
    print('All early-frequency checks passed')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group()
    g.add_argument('--write',action='store_true')
    g.add_argument('--upto',type=int,metavar='N',help='length 675000001 through 10^200')
    g.add_argument('--nth',type=int,metavar='R',help='positive rank through 10^198')
    g.add_argument('--range',type=int,nargs=2,metavar=('A','B'),help='inclusive, 0 through 10^200')
    g.add_argument('--cell',type=int,metavar='D',help='label 20002 through 10^99')
    g.add_argument('--distribution',nargs=2,metavar=('N','X'),
                   help='length through 10^10 and rational 0 <= X <= 1')
    args=ap.parse_args()
    try:
        if args.upto is not None:
            report(args.upto)
        elif args.nth is not None:
            natural(args.nth,1,10**198)
            print('Rank',args.nth)
            report(select(args.nth))
        elif args.range is not None:
            a,b=args.range
            natural(b,0,MAX)
            print('Early changes in the inclusive interval',a,b,interval(a,b))
        elif args.cell is not None:
            natural(args.cell,FIRST,10**99)
            a,b,t,c,w,L,U=cell(args.cell)
            print('Eligible interval',a,c)
            print('First, last, step, count',b+1,t,3,w)
            print('Minimum and maximum of delta',L,U)
        elif args.distribution is not None:
            n,x=args.distribution
            n,x=int(n),Q(x)
            result=distribution(n,x)
            m=count(n)
            print('Cut level for Y',35+22*x)
            for title,u,v in zip(('All','Early','Other'),result,(n-BASE,m,n-BASE-m)):
                print(title,u,'of',v,'fraction',Q(u,v) if v else 'empty sample')
        else:
            run(args.write)
    except (ValueError,ZeroDivisionError) as exc:
        ap.error(str(exc))


if __name__=='__main__':
    main()
