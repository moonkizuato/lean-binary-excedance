"""Verify the three-solution theorem and its two local lists.

Only Python's standard library is used. All combinations are unordered
within an equal-weight group. Decimal codes use no leading zeros.
"""
import argparse
import csv
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, groupby, islice, product
from math import comb, prod
from pathlib import Path

sys.dont_write_bytecode = True
import few
from few import EV, certify, det, ordinary, profiles, require, validate


def counts(n):
    total, one, two, _ = few.profile_counts(n)
    three = 0 if n < 6 else (n-4) << (n-6)
    return total, one, two, three, total-one-two-three


def counts_csv(limit=64):
    header = 'width,feasible,one,two,three,at_least_four'
    return '\n'.join([header]+[','.join(map(str, (n,*counts(n)))) for n in range(1,limit+1)])+'\n'


def local_profile(n, q):
    require(n >= 4 and q in (1,2), 'block size')
    return (2,)*q+(n-1,)*(n-q)


def shape(a):
    n = len(a)
    if a[0] == n-1:
        return 'equal'
    if a[0] == 1 and a[1] == n-1:
        return 'triple' if n == 3 else 'twin'
    if n >= 4 and a[0] == 2 and (a[1] == n-1 or a[1] == 2 and a[2] == n-1):
        return 'short' if n < 6 else 'three'
    return 'other'


def parts(c):
    validate(c)
    start = 0
    for j, h in enumerate(c):
        if j == h:
            piece = tuple(t-start for t in c[start:j+1])
            yield start, piece, shape(piece)
            start = j+1


def slot_count(c):
    size, used = 1, 0
    for h, group in groupby(c):
        copies = len(list(group))
        size *= comb(h+1-used, copies)
        used += copies
    return size


def max_node(n, q):
    """The integer cap from C(max node, number of heavy rows) <= n(n-1)."""
    s = n-q
    require(s >= 1, 'missing heavy rows')
    v = s
    while comb(v+1,s) <= n*(n-1):
        v += 1
    return v


@lru_cache(maxsize=32)
def enumerate_nodes(n, q):
    c = local_profile(n, q)
    cap = max_node(n,q)
    result = []
    for light, heavy in product(combinations((1,2,3,6),q),
                                combinations(range(1,cap+1),n-q)):
        k = tuple(x-1 for x in light+heavy)
        d = det([ordinary(n,h,t) for h,t in zip(c,k)])
        if abs(d) == 1:
            require(all(t <= h for t,h in zip(k,c)), 'unexpected late word')
            result.append(k)
    return tuple(result)


def short_csv():
    out = ['width,light_rows,zero_labels,decimal_codes,ordinary,B,T']
    for n in (4,5):
        for q in (1,2):
            c = local_profile(n,q)
            for k in enumerate_nodes(n,q):
                xs, signs = certify(c,tuple(zip(c,k)),0)
                out.append(','.join(map(str,(n,q,' '.join(map(str,k)),' '.join(map(str,xs)),*signs))))
    return '\n'.join(out)+'\n'


def special(a, kind):
    if kind == 'triple':
        return ((0,0,2),(1,0,1),(1,0,2),(1,1,2))
    if kind == 'short':
        return enumerate_nodes(len(a),a.count(2))
    return None


def bound(c):
    v, exact = 1, True
    for start, a, kind in parts(c):
        ext = special(a,kind)
        size = len(ext) if ext else slot_count(a)
        if kind == 'other':
            require(size >= 4, 'unclassified small orbit')
            exact = False
        v *= size
    return v, exact


def aligned(a):
    """Give equal weights their slots together, with no duplicate positions."""
    groups = [(h,len(list(g))) for h,g in groupby(a)]

    def rec(i, free, prefix):
        if i == len(groups):
            yield prefix
            return
        h, size = groups[i]
        for block in combinations((j for j in free if j <= h),size):
            k = tuple(h-j for j in reversed(block))
            yield from rec(i+1, tuple(j for j in free if j not in block), prefix+k)
    yield from rec(0,tuple(range(len(a))),())


@lru_cache(maxsize=4096)
def first_four(a,kind):
    return (special(a,kind) or tuple(islice(aligned(a),4)))[:4]


def examples(c, limit=4):
    require(1 <= limit <= 4,'example limit')
    domains = [first_four(a,kind) for _,a,kind in parts(c)]
    for bits in islice(product(*domains),limit):
        yield tuple(zip(c,(x for k in bits for x in k)))


def response(n, u, a):
    return u*comb(n-2,a)-comb(u,2)*comb(n-1,a)+comb(u,3)*comb(n,a)


def hole_check(limit=24):
    # Calculate the heavy volume from the two missing nodes. Also form
    # the full ordinary matrix directly through n=12, including nonunits.
    cases = direct = volumes = 0
    for n in range(6,limit+1):
        for q in (1,2):
            s,d = n-q,n-q+2
            c = local_profile(n,q)
            winners = set()
            for a,b in combinations(range(1,d+1),2):
                raw = (b-a)*comb(d,a)*comb(d,b)
                require(raw%d == 0, 'nonintegral gap formula')
                vol = raw//d
                heavy = tuple(x for x in range(1,d+1) if x not in (a,b))
                if n <= 12:
                    matrix = [[comb(x,j+1) for j in range(s)] for x in heavy]
                    require(det(matrix) == vol, 'volume formula')
                    volumes += 1
                for nodes in combinations((1,2,3,6),q):
                    if q == 1:
                        u, = nodes
                        delta = comb(d,a)*response(n,u,b)-comb(d,b)*response(n,u,a)
                    else:
                        u,v = nodes
                        delta = response(n,u,a)*response(n,v,b)-response(n,u,b)*response(n,v,a)
                    require(n*(n-1)*delta%vol == 0, 'minor divisibility')
                    k = tuple(x-1 for x in nodes+heavy)
                    cases += 1
                    if n <= 12:
                        value = det([ordinary(n,h,t) for h,t in zip(c,k)])
                        require(abs(value) == abs(delta), 'disagreement with full determinant')
                        direct += 1
                    if abs(delta) == 1:
                        winners.add(k)
            slots = set(aligned(c))
            require(winners == slots and len(winners) == 3,'wrong three-set list')
            if n <= 12:
                require(winners == set(enumerate_nodes(n,q)),'direct node search')
            for k in sorted(winners):
                certify(c,tuple(zip(c,k)),11)
    return cases,direct,volumes


def catalogue():
    with (EV/'single-pool.csv').open(encoding='utf-8-sig',newline='') as f:
        pool = {int(r['id']):(int(r['relative_weight']),int(r['zero_height']))
                for r in csv.DictReader(f)}
    reported = dict(few.reported())
    exact = {c:set() for c,(_,total,_) in reported.items() if total<=3}
    late = 0
    with (EV/'single-lists.csv').open(encoding='utf-8-sig',newline='') as f:
        for row in csv.DictReader(f):
            tags = tuple(pool[int(i)] for i in row['row_ids'].split())
            c = tuple(t[0] for t in tags)
            if int(row['offset']):
                require(reported[c][0]>=4, 'arrival on a profile with at most three sets')
                late += 1
            if c in exact:
                exact[c].add(tags)
    require(late == 1040 and len(exact) == 359, 'catalogue coverage')
    return reported,exact,late


def audit(through):
    require((EV/'three-counts.csv').read_text(encoding='utf-8-sig') == counts_csv(),'formula table')
    require((EV/'three-short.csv').read_text(encoding='utf-8-sig') == short_csv(),'short lists')
    found = [len(enumerate_nodes(n,q)) for n in (4,5) for q in (1,2)]
    require(found == [7,9,5,5],'short exceptions')
    print('Short counts at lengths 4 and 5, one then two light rows:', *found)
    print('Hole tests through 24, full matrices and volumes through 12:', *hole_check())
    ref,small,late = catalogue()
    print('Widths and numbers of profiles: total, one, two, three, at least four')
    checked = shown = both = same = 0
    for n in range(1,through+1):
        totals = Counter()
        for c in profiles(n):
            size, exact = bound(c)
            group = min(size,4)
            labels = list(examples(c))
            require(len(labels)==len(set(labels))==group,'distinct witnesses')
            totals[group] += 1
            checked += 1
            if n<=8:
                initial,stable,last = ref[c]
                require(group==min(initial,4)==min(stable,4),'class mismatch')
                if exact:
                    require(initial==stable==size and last==0,'wrong exact product')
                if group<4:
                    require(set(labels)==small[c], 'wrong label set')
                    same += 1
            for tags in labels:
                if n<=8:
                    for m in (0,7):
                        certify(c,tags,m)
                        both += 1
                else:
                    require(abs(det([ordinary(n,h,k) for h,k in tags]))==1,'ordinary determinant')
                shown += 1
        require((sum(totals.values()),*(totals[x] for x in range(1,5))) == counts(n), 'counts')
        if n>=6:
            require(totals[3]==2*counts(n-2)[2] and sum(totals[x] for x in (1,2,3))==
                    3*(n+8)*2**(n-6),'shift relation')
        print(n,*counts(n))
    require(same==len(small),'missing small profile')
    print('Catalogues of size <=3 matched by labels:',same)
    print('Late sets with at least four initial solutions:',late)
    print('Profiles generated:',checked,'witness sets:',shown)
    print('Three determinants through width 8 at offsets 0 and 7:',both)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through',type=int,choices=range(8,13),default=10)
    p.add_argument('--profile',type=int,nargs='+')
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--write',type=Path,help='new directory for the two CSV files')
    args=p.parse_args()
    if args.write is not None:
        args.write.mkdir()
        for name,data in [('three-counts.csv',counts_csv()),('three-short.csv',short_csv())]:
            (args.write/name).write_bytes(data.encode('ascii'))
        return
    if args.profile is None:
        audit(args.through)
        return
    require(args.offset>=0,'negative offset')
    c=tuple(args.profile)
    v,exact=bound(c)
    print('Profile:',*c)
    print('Local pieces:',*parts(c))
    print('Total:' if exact else 'Lower bound:',v,'(showing up to four sets)')
    for tags in examples(c):
        xs,ds=certify(c,tags,args.offset)
        print('Words:',*xs,'ordinary/B/T determinants:',*ds)


if __name__=='__main__':
    main()
