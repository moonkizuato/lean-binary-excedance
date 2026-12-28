"""Independent interval-placement, renewal and density checks.

No search heuristics are used. For each occurrence the sorted profile is
read as a multiset, with one count per height. Column intervals are closed.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import argparse
import csv
import sys

sys.dont_write_bytecode = True
from directions import all_profiles, by_formula, validated, load_records
from profiles import canonical, weight_vector
from verify import ROOT, check_basis, require

HEADER = ["arity", "profiles", "finite_bound", "end_marked", "anywhere_marked",
          "undecided", "single_pieces", "single_marked", "single_unmarked"]
DOUBLE = (3,3,4,5,5,5)


def patterns(markers):
    """Store the required counts by distance below the largest weight."""
    return [(p, tuple((p[-1]-h, n) for h, n in sorted(Counter(p).items(),reverse=True)))
            for p in (*markers,DOUBLE)]


def windows(b, rules):
    cnt = Counter(b)
    for h, count in cnt.items():
        if count < 2:
            continue
        for p, need in rules:
            if len(p) <= h+1 and all(cnt[h-z] >= c for z,c in need):
                yield h+1-len(p), p


def plan(b, rules):
    """Maximum number of independent parameters using disjoint intervals."""
    n = len(b)
    opt = [(0,())]*(n+1)
    choices = [[] for _ in range(n+1)]
    for start, p in windows(b, rules):
        choices[start+len(p)].append((start,p))
    for end in range(1,n+1):
        opt[end] = opt[end-1]
        for start,p in choices[end]:
            value, prefix = opt[start]
            value += 2 if p == DOUBLE else 1
            if value > opt[end][0]:
                opt[end] = value, prefix+((start,p),)
    return opt[-1]


def construct(b, intervals, markers, args):
    """Fill the remaining slots by sorted weights and return words in slot order."""
    n = len(b)
    words = [None]*n
    left = list(b)
    pos = 0
    for start, p in intervals:
        if p == DOUBLE:
            a,t = args[pos:pos+2]
            q = ((2 << a)+1) << t
            core = [8*q+7,11,22,45,61,62]
            pos += 2
        else:
            r,s,w,_ = markers[p]
            core = [(1 << (s+args[pos]))+r, *w]
            pos += 1
        for i,x in enumerate(core):
            require(words[start+i] is None, 'intersecting intervals')
            left.remove(x.bit_count()+start)
            words[start+i] = ((x+1) << start)-1
    require(len(args) == pos, "parameter count")
    for i,x in enumerate(words):
        if x is None:
            v = left.pop(0)
            require(v >= i, 'slot assignment')
            words[i] = canonical(i,v)
    require(weight_vector(words) == b, "weights")
    return tuple(words)


def tally(markers, end):
    """Enumerate only unmarked single pieces, then count ordered sequences."""
    rules = patterns(markers)
    previous = [(0,)]
    primitive = [0]
    free = [1]
    finite_by_piece = [1]
    for n,cat,base_finite,old,_,single,*_ in by_formula(markers,end):
        # A strict piece of size n has first entry 1..(second entry).
        # Any marker in the shortened list shifts up by one and survives.
        if n > 1:
            previous = [(a,)+tuple(x+1 for x in p) for p in previous
                        for a in range(1,p[0]+2)]
            previous = [p for p in previous if not next(windows(p,rules), None)]
        primitive.append(len(previous))
        free.append(sum(primitive[i]*free[n-i] for i in range(1,n+1)))
        # A first block of length at most four, then lengths one to
        # three. Both three-row endings are available at every height.
        f = finite_by_piece
        finite = cat if n < 5 else f[n-1]+f[n-2]+2*f[n-3]
        if n>=2:
            require(finite+1 == 3*2**(n-2)+3*(n%3==1), 'closed count')
        f.append(finite)
        require(base_finite <= finite <= free[n] <= cat-old, 'inconsistent bounds')
        yield (n,cat,finite,old,cat-free[n],free[n]-finite,single,
               single-primitive[n],primitive[n])


def geom(j, cap):
    return Fraction(1, 2**min(j+1,cap))


def renewal(markers):
    """Check the two 18-state linear equations by substitution over Q."""
    needs = [tuple(p.count(i) for i in range(1,5)) for p in markers if len(p)==5]
    def hit(a,b,c,x):
        return any(all(q>=r for q,r in zip((a,b,c,x), need)) for need in needs)
    states = list(product(range(2),range(3),range(3)))
    # Lexicographic state order, waiting time and bonus probability.
    u = [2738,2544,2304,2582,2368,2304,2582,2112,2048,
         2666,2544,2048,2582,2368,2048,2582,2112,2048]
    v = [9615,8366,12416,8469,7214,12416,8469,20694,24064,
         9227,8366,9408,8469,7214,9408,8469,20694,24064]
    U = {s:Fraction(x,229) for s,x in zip(states,u,strict=True)}
    V = {s:Fraction(x,117248) for s,x in zip(states,v,strict=True)}
    length,bonus = Fraction(4),Fraction()
    for a,b,c in states:
        initial = geom(a,1)*geom(b,2)*geom(c,2)
        more_u = more_v = reward = Fraction()
        for x in range(6):
            chance = geom(x,5)
            if b>=2 and c>=1 and x>=3:
                require(hit(a,b,c,x), "double implies single")
                reward += chance
            if not hit(a,b,c,x):
                nxt = (min(1,b),c,min(2,x))
                more_u += chance*U[nxt]
                more_v += chance*V[nxt]
        require(U[a,b,c] == 1+more_u and V[a,b,c] == reward+more_v,
                "renewal equations")
        length += initial*U[a,b,c]
        # A length-five cycle has no spare slot for the six-row construction.
        bonus += initial*more_v
    return length, bonus, (1+bonus)/length


def direct(markers, data):
    """Independent full counts by sorted lists, ignoring the piece recursion."""
    rules = patterns(markers)
    rank = Counter()
    examples = {}
    for row in data[:12]:
        n = row[0]
        finite = 0
        for b in all_profiles(n):
            l = 0
            small = True
            for i,x in enumerate(b):
                if x == i:
                    small &= i<4 or i-l<3
                    l = i+1
            window = all(any(b[j]==j for j in range(i-2,i+1)) for i in range(3,n))
            require(window==small, "window criterion")
            finite += small
            d, spans = plan(b,rules)
            require(not (small and d), "contradictory tests")
            rank[n,d] += 1
            if d:
                examples.setdefault((n,d),(b,spans))
        require(sum(t for (m,_),t in rank.items() if m==n) == row[1] and
                row[1]-rank[n,0] == row[4] and finite==row[2], "direct coverage")
    for (n,d),(b,spans) in examples.items():
        seen = set()
        for args in product((0,1,7),repeat=d):
            w = construct(b,spans,markers,args)
            check_basis(w)
            key = frozenset(w)
            require(key not in seen, "distinct parameters")
            seen.add(key)
    return rank


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', type=Path, help="write a new CSV")
    args = parser.parse_args()
    markers = validated(load_records())
    require(DOUBLE not in markers, "double counted twice")
    data = list(tally(markers,20))
    if args.write:
        with args.write.open('x',encoding='utf-8',newline='') as out:
            csv.writer(out,lineterminator='\n').writerows([HEADER,*data])
    else:
        with (ROOT/'evidence/packing.csv').open(encoding='utf-8-sig',newline='') as src:
            rows = csv.reader(src)
            require(next(rows) == HEADER and [tuple(map(int,r)) for r in rows] == data,
                    "packing CSV differs")
    rank = direct(markers,data)
    print("Direct counts at arity 12 by number of parameters:",
          sorted((d,n) for (m,d),n in rank.items() if m==12))
    print("Full direct counts agree through arity 12. At arity 20:",*data[-1])
    require(sum(7**(4-j)*4**j for j in range(5))==5261 and 4*7**3*4==5488, "weights")
    def polynomial(n):
        return (2*n+1)*(n+1)**2
    require(all((polynomial(n)*5261**n <= 5488**n)==(n>=451)
                for n in range(1,1001)), "threshold")
    mean,bonus,rate = renewal(markers)
    require((mean,bonus,rate)==(Fraction(3371,229),Fraction(17961,234496),
                                Fraction(252457,3451904)), "renewal values")
    print(f"Mean length {mean}, bonus {bonus}, rate {rate} ({float(rate):.9f})")


if __name__ == '__main__':
    main()
