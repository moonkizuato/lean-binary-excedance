"""Exact checks of the gap changes for four-site maxima.

Use --length N for positions at the support switch and at its nominal
approximation, --arc N U V for a scaled interval, or --move N A for
a labeled change. U and V are rational numbers such as 6.75 and 6751/1000.
No option verifies the recorded table. --write regenerates it.
"""
import argparse
import csv
import io
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import four_sites as old

START = 675_000_001
FULL = 675_100_001
MAX_N = 10**200
X0, X1 = Q(27,4), Q(6751,1000)
TABLE = Path(__file__).resolve().parents[1] / 'evidence' / 'gap-switches.csv'
LENGTHS = (
    START, START+1, 675054001, 675054002, FULL, 675240022, 675270028,
    700000000, 10**9, 10**9+1, 10**10, 10**11, 10**12, 10**12+1,
    10**14+1, 10**15, 10**18+1, 10**24, 10**30, 10**40,
    10**60+1, 10**80, 10**120, 10**200,
)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def length(n):
    check(type(n) is int and START <= n <= MAX_N, 'expected length 675000001 through 10^200')


def sign(x):
    return (x > 0) - (x < 0)


def surd(u, v, d):
    """Sign of u + v sqrt(d). All inputs may be rational."""
    check(d >= 0, 'negative radicand')
    if d == 0 or v == 0:
        return sign(u)
    if u == 0 or sign(u) == sign(v):
        return sign(v)
    return sign(u)*sign(u*u-v*v*d)


def width(n, b, c, add):
    """Greatest integer d with 27 d^2 + c < b d + 16 n."""
    d = (b+isqrt(1728*n+add))//54
    check(27*d*d+c < b*d+16*n and 27*(d+1)**2+c >= b*(d+1)+16*n,
          'consecutive quadratic tests disagree')
    return d


def block(n, d):
    return (n % 3 == d % 3 and 27*d*d+31 < 89*d+16*n
            and 57*d+16*n <= 27*d*d+17)


def indices(n):
    length(n)
    a = (n+2-width(n,89,31,4465))//3
    b = (n+2-width(n,57,17,1305))//3
    check(0 < a <= b <= a+1 and 2*b < n-1, 'endpoint indices')
    check(block(n,n-3*a) == (b > a), 'integer interval rule')
    return a,b


def vector(n, a):
    check(0 < 2*a < n-1, 'invalid gap')
    return ((0,a),(a,n-a),(n-1-a,n-a),(n-1,a))


def pair(u, v, d):
    """Product in the basis 1, sqrt(d)."""
    return u[0]*v[0]+d*u[1]*v[1], u[0]*v[1]+u[1]*v[0]


def plus(*terms):
    return tuple(map(sum,zip(*terms)))


def scale(k, x):
    return k*x[0], k*x[1]


def scaled_index(n, x):
    """Compare the actual score polynomials at z^2=x/(n-1)."""
    length(n)
    check(isinstance(x,(int,Q)) and X0 <= x <= X1, 'expected a rational X in [6.75,6.751]')
    d = Q(n-1)/x  # 1/z = sqrt(d)
    check(d >= 10**8, 'the weight exceeds 1/10000')
    twice = isqrt(4*d.numerator//d.denominator)
    up = twice + (twice*twice < 4*d)
    a = (n-up)//3
    check(surd(n-3*a,-2,d) >= 0 and surd(n-3*a-3,-2,d) < 0, 'floor at scaled weight')
    i,j = (n-1)//2,n//2
    three = scale(d,pair((i-1,2),(j-1,2),d))
    def score(k):
        part = (k-1,2)
        return plus(scale(n-1-2*k,pair(part,part,d)),(4*d*d+2*(k-1)*d,0))
    u,v = score(a),score(a+1)
    test = surd(*plus(v,scale(-1,u)),d)
    check(test != 0,'unexpected tie at a rational squared weight')
    check(surd(*plus(v if test>0 else u,scale(-1,three)),d)>0, 'four sites must win')
    return a+(test>0)


def arc(n, u=X0, v=X1):
    check(u < v, 'require a nonempty scaled interval')
    a,b = scaled_index(n,u),scaled_index(n,v)
    check(a <= b, 'backwards gap change')
    if u == X0:
        check(a==indices(n)[1],'nominal gap disagreement')
    return a,b,b-a


def edge(n):
    length(n)
    return min(X1,Q(n-1,10**8))


def schedule(n):
    a,b = indices(n)
    c = scaled_index(n,edge(n))
    check(c>=b,'wrong index at the cap')
    return a,b,c


def radical(n, a):
    """Exact representation of z=(sqrt(D)-2H)/C for a change a -> a+1."""
    length(n)
    check(type(a) is int and 0 < 2*a < n-3, 'invalid lower gap')
    b = n-1-2*a
    H,C = b-2*a,(2*a-1)*b-2*a*a
    D = 4*H*H+6*C
    check(C>0 and D>0, 'no scheduled positive root')
    return D,H,C


def audit_root(n,a):
    """Check the exact quadratic root by comparisons in its degree-two field."""
    D,H,C = radical(n,a)
    check((n-a-2)**2 < D < (n-a-1)**2, 'radical outside the open unit interval')
    v = (Q(H,3),Q(1,6))  # v=1/z
    t = pair(v,v,D)
    def sg(w):
        return surd(*w,D)
    check(sg(plus(v,(-10000,0))) >= 0,'root exceeds weight cap')
    check(sg(plus((n-1,0),scale(-old.LEFT,t))) > 0,'root below the zone')
    check(sg(plus((n-1,0),scale(-X1,t))) < 0,'root above the zone')
    check(sg(plus((n-3*a,0),scale(-2,v)))>0 and
          sg(plus((n-3*a-3,0),scale(-2,v)))<0, 'wrong neighboring pair')
    i,j = (n-1)//2,n//2
    def R(k):
        return plus((k-1,0),scale(2,v))
    def Q4(k):
        return plus(scale(n-1-2*k,pair(R(k),R(k),D)),
                    scale(4,pair(t,t,D)),scale(2*(k-1),t))
    y = pair(t,pair(R(i),R(j),D),D)
    u,w = Q4(a), Q4(a+1)
    check(u == w, 'quadratic root fails the score equality')
    delta = plus(u,scale(-1,y))
    check(sg(delta)>0,'three sites have not yet lost')
    check(surd(delta[0],-delta[1],D)>0,'conjugate test failed')
    check(sg(plus(scale(-6,t),scale(4*H,v),(C,0))) == 0,'jump equation')
    return D,H,C


def enclose(n, a, places=None):
    """Adjacent ticks, checked from the raw height polynomial on both sides."""
    D,H,C = audit_root(n,a)
    if places is None:
        places = 2*len(str(n))+32
    check(type(places) is int and 0 < places <= 1200, 'invalid decimal precision')
    grid = 10**places
    k = (isqrt(D*grid*grid)-2*H*grid)//C
    check((C*k+2*H*grid)**2 < D*grid**2 < (C*(k+1)+2*H*grid)**2 and
          0<C*k+2*H*grid,'grid too coarse for the radical')
    for i,step in [(k,0),(k+1,1)]:
        q = old.independent(n,i,grid)
        check(q==(vector(n,a+step),),'grid misses a neighboring winner')
        check(sign(old.gap_test(a,n-1-2*a,i,grid))==2*step-1, 'wrong switch direction')
    return Q(k,grid),Q(k+1,grid)


def separation(n,a,b):
    check(a < b, 'expect increasing labels')
    p,q = enclose(n,a)
    r,s = enclose(n,b)
    d = Q(3,2)*(b-a)
    check(0 < 1/q-1/r-d < 1/p-1/s-d < Q(3,20000), 'reciprocal spacing')
    return 1/q-1/r-d,1/p-1/s-d


def check_length(n):
    a,b,c = schedule(n)
    # Independent root search by normalized score comparisons.
    lo,hi = old.second(n)['exact']
    for z in {lo,hi}:
        i,_,l,r = old.scores(n,z.numerator,z.denominator)
        check(l!=r and a==i+(r>l),'switch enclosure predicts a different first gap')
    check(scaled_index(n,X0)==b,'nominal gap')
    if a<b:
        l,r = enclose(n,a)
        check(hi < l < r and (n-1)*r*r < X0, 'early label')
    if b<c:
        for label in {b,(b+c-1)//2,c-1}:
            l,r = enclose(n,label)
            check(X0 < (n-1)*l*l < (n-1)*r*r < edge(n),'later label')
    if a+1<c:
        separation(n,a,c-1)
    return n,a,b,c,b-a,c-b,c-a+1


def table():
    out = io.StringIO()
    w = csv.writer(out,lineterminator='\n')
    w.writerow(['n','actual','nominal','upper','early','later','distinct'])
    for n in LENGTHS:
        w.writerow(check_length(n))
    return out.getvalue()


def cubic_sign(n,a):
    """Sign of the actual contest at a neighbor root via a cubic in 1/z.

    No reduction modulo the support polynomial is used. W=6/z, and
    the expression below equals 216 times the cubic from page 12.
    """
    D,H,_ = radical(n,a)
    W = (2*H,1)
    square = pair(W,W,D)
    i,j = (n-1)//2,n//2
    B = plus(scale(2,W),(6*(a-1),0))
    P = plus(scale(6*(n-1-2*a),pair(B,B,D)),
             scale(6*(2*(a-1)-(i-1)*(j-1)),square),
             scale(-2*(n-3),pair(W,square,D)))
    return surd(*P,D)


def check_blocks():
    # Boundary ticks for both quadratics and both mod-three neighbors.
    targets = set(range(START,START+3001))
    for d in list(range(20000,20100))+[10**k+j for k in (6,9,15,21,30,45,70,99) for j in range(9)]:
        for j in [(27*d*d-89*d+31)//16,(27*d*d-57*d+17)//16]:
            targets.update(n for n in range(j-4,j+5) if START <= n <= MAX_N)
    hits = 0
    for n in sorted(targets):
        a,b = indices(n)
        # Check floors without calling the square-root width formula.
        r = isqrt((16*n)//27)
        actual = [j for j in range(r-2,r+6) if block(n,j)]
        check(actual==([n-3*a] if a<b else []),'distinct label interval')
        check((cubic_sign(n,a-1),cubic_sign(n,a)) == (-1,1),'support score across proposed gap')
        hits += len(actual)
        check(scaled_index(n,X0)==b,'nominal rounding at a boundary')
    return len(targets),hits


def check_families():
    values = list(range(1667,2667))+[10**i+j for i in (5,10,20,50,90) for j in range(3)]
    for k in values:
        a = 81*k*k-4*k
        check(indices(243*k*k+1)==(a,a),'stationary family')
        b = 81*k*k-10*k
        check(indices(243*k*k-18*k+1)==(b,b+1),'moving family')
    return 2*len(values)


def check_windows():
    total = 0
    for n in (FULL,675240022,10**9,10**12+1,10**18,10**30,10**80,10**200):
        for j in range(64):
            u = X0+Q(j,64000)
            v = u+Q(1,64000)
            a,b,count = arc(n,u,v)
            # Bound sqrt((n-1)/X) above and below on a uniform integer grid.
            G = 10**24
            left = isqrt((n-1)*G*G*u.denominator//u.numerator)
            right = isqrt((n-1)*G*G*v.denominator//v.numerator)
            check(Q(2*(left-right+1),3*G)-Q(10001,10000)<count<
                  Q(2*(left-right-1),3*G)+1,'square-root law')
            if count:
                for k in {a,b-1}:
                    l,r = enclose(n,k)
                    check(u < (n-1)*l*l < (n-1)*r*r < v, 'scaled subinterval')
            total += 1
    return total


def report(n):
    a,b,c = schedule(n)
    print('Length',n)
    print('Four-site winner at the second switch',vector(n,a))
    print('All winners at the second switch', 2 if n%2 else 3)
    print('Unique winner at the nominal weight',vector(n,b))
    print('Endpoint gaps',a,b,c,'at scaled cap',edge(n))
    print('Changes before and after the nominal weight',b-a,c-b)
    print('Distinct four-site winners',c-a+1)
    if a<c:
        print('Inclusive change labels',a,c-1)


def run(write=False):
    print('Boundary lengths, early changes',*check_blocks())
    print('Cubic sign checks per boundary length',2)
    print('Two explicit families, lengths',check_families())
    rows=table().encode('ascii')
    if write:
        TABLE.write_bytes(rows)
    check(TABLE.read_bytes()==rows,'stored table differs')
    print('Endpoint certificates',len(LENGTHS))
    print('Scaled subintervals',check_windows())
    long = 10**12+1
    a,b,c = schedule(long)
    for k in range(a,c):
        audit_root(long,k)
    print('All changes at length',long,c-a)
    print('Reciprocal excess',*old.decimal(separation(long,a,c-1),16))
    n=675054001
    report(n)
    a=indices(n)[0]
    check(enclose(n,a)[1] < Q(5,50002) < old.second(n)['nominal'][0], 'location of rounding trap')
    print('Irrational gap switch',*old.decimal(enclose(n,a),28))
    print('All gap-switch checks passed')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group()
    g.add_argument('--write',action='store_true')
    g.add_argument('--length',type=int,metavar='N')
    g.add_argument('--arc',nargs=3,metavar=('N','U','V'))
    g.add_argument('--move',nargs=2,type=int,metavar=('N','A'))
    args=ap.parse_args()
    try:
        if args.length is not None:
            report(args.length)
        elif args.arc is not None:
            n,u,v=args.arc
            print('Initial gap, final gap, changes',*arc(int(n),Q(u),Q(v)))
        elif args.move is not None:
            n,a=args.move
            lo,_,hi=schedule(n)
            check(lo<=a<hi,'label outside the available range')
            D,H,C=radical(n,a)
            print('Exact weight (sqrt(D)-2H)/C')
            print('D H C',D,H,C)
            print('Open bracket',*old.decimal(enclose(n,a),2*len(str(n))+32))
            print('Winners',vector(n,a),vector(n,a+1))
        else:
            run(args.write)
    except (ValueError,ZeroDivisionError) as exc:
        ap.error(str(exc))


if __name__=='__main__':
    main()
