"""Independent finite checks for the prefix tests, counts and rank argument.

Run with Python 3.10+. This script reads the two catalogues and recomputes all
small examples used below. It is not used by Lean or the modular sieve.
"""
from collections import Counter
from itertools import combinations
from math import comb
from functools import lru_cache
import sys

sys.dont_write_bytecode = True
from verify import blocks, check_basis, det, literal, require, triangle

FIXED = (11, 22, 45, 61, 62)


def volume(w):
    return det([blocks(x, len(w)) for x in w])


def pull(c):
    # Pull a linear form back through the transition for appending 1.
    return [(i+1)*v + extra for i,(v,extra) in enumerate(zip(c, c[1:]+[0]))]


def six_check():
    fixed_rows = [blocks(x, 6) for x in FIXED]
    c = [(-1)**i * det([v[:i]+v[i+1:] for v in fixed_rows]) for i in range(6)]
    require(c == [-11,6,-9,22,-75,329], "six-row cofactors")
    d = pull(pull(pull(c)))
    require(d == [-1,0,0,1768,20564,71064], "prefix coefficients")
    for sample in (7,103,199,391):
        require(volume((sample,*FIXED)) == -1, "six-row test value")
    require([volume((2**i,5,6)) for i in (1,2,3)] == [1,-1,-5], "window counterexample")
    print("Signed cofactors", c)
    print("Pulled back through 111", d)
    # Generate sparse prefixes by subsets of positions. Include both endpoints.
    seen = set()
    hist = Counter()
    fixed_t = [triangle(x, 6) for x in FIXED]
    for weight in range(3):
        for places in combinations(range(97),weight):
            q = sum(2**i for i in places)
            word = 8*q+7
            tup = (word,*FIXED)
            key = tuple(sorted(tup))
            length = max(x.bit_length() for x in key)
            require(key not in seen and len(set(key)) == 6 and length <= 100,"duplicate or length")
            seen.add(key)
            hist[length] += 1
            db = det([blocks(word,6),*fixed_rows])
            dt = det([triangle(word,6),*fixed_t])
            require(db == -1 and abs(dt) == 1, "wrong determinant")
            require(dt == db*(-1)**(15+sum(x.bit_count() for x in tup)), "signed basis change")
    count = 0
    for width in range(6,101):
        count += hist[width]
        k = width-3
        require(count == 1+k+comb(k,2), f"wrong count at {width}")
    require(count == len(seen) == 4754, "wrong 100-bit count")
    print(f"Six rows: {count} distinct sets, both signed determinants, all 95 cutoffs from 6 to 100.")


@lru_cache(None)
def row_at(x,m):
    return blocks(x,m)


def gap_list(x):
    return [len(s) for s in bin(x)[2:].split('1')[1:]] if x else []


def pair_checks():
    tested = unit = 0
    for h in range(1,11):
        rows = []
        for code in range(1<<10):
            if code.bit_count()!=h:
                continue
            a, b = blocks(code,h+1)[-2:]
            top = 1
            for i,g in enumerate(gap_list(code),1):
                top *= (i+1)**g
            lo = 0
            for j in range(1,h+1):
                cur = j
                for i,g in enumerate(gap_list(code),1):
                    cur *= (i+(i<j))**g
                lo += cur
            require((lo,top)==(a,b),"last two columns")
            rows.append((code,a,b))
        for (x,a,b),(y,c,d) in combinations(rows,2):
            tested += 1
            if abs(a*d-b*c)==1:
                unit += 1
                require(2**h-1 in (x,y), "two-row block without a pure word")
    print(f"Two-row lemma: all {tested} same-weight pairs through ten bits, {unit} unit blocks.")


def check_shortened(w,stats):
    m=len(w)
    s=det([row_at(y,m) for y in w])
    require(abs(s)==1, "shortened determinant")
    weights = sorted(x.bit_count() for x in w)
    require(all(b>=i for i,b in enumerate(weights)), "triangular support")
    surplus = sum(weights)-comb(m,2)
    paired = 0
    for i,x in enumerate(w):
        b=x.bit_count()
        if b == m-1:
            continue
        # A first bit before the suffix starts in the second state
        # after subtracting the constant row.
        new = row_at(2**x.bit_length()+x,m)
        term = [a-b for a,b in zip(new,row_at(x,m))]
        matrix = [row_at(y,m) for y in w]
        matrix[i] = term
        slope = det(matrix)
        if x==2**b-1 and 2**(b+1)-1 in w:
            paired += 1
            require(slope == -s, "paired sign in the rank argument")
        if slope==0:
            stats['flat']+=1
            for n in (0,1,2,10,39):
                sample = x+(1<<(n+x.bit_length()))
                matrix[i] = row_at(sample,m)
                require(det(matrix)==s, "one-bit replacement")
        stats['eligible']+=1
    require(paired>=m-1-2*surplus, "paired count")
    require(surplus+paired>=m//2,"rank budget")
    stats['families']+=1
    stats['paired']+=paired


def small_sets():
    stats=Counter()
    for module,name in [('Triples','catalogue'),('Four','examples4')]:
        for w in literal(module,name):
            check_shortened(tuple(w),stats)
    n=0
    for w in combinations(range(31),5):
        # 31 is the only five-bit code of forbidden weight.
        if w[-1].bit_count()!=4 and all(x.bit_count()<4 for x in w):
            continue
        if abs(det([row_at(x,5) for x in w]))==1:
            n+=1
            check_shortened(w,stats)
    for w in [(7,*FIXED),(22,27,29,30,58),(2,3,13,15,30)]:
        check_basis(w)
        check_shortened(w,stats)
    print(f"All {comb(31,5)} five-word candidates through length five: {n} bases.")
    print(f"Shortened examples: {stats['families']} sets, {stats['eligible']} eligible rows, "
          f"{stats['paired']} paired signs and {stats['flat']} zero slopes.")
    for m in range(1,241):
        best=max(h+2*k for h in range(m//5+1) for k in range((m-5*h)//6+1))
        require(best == 2*(m//6)+(m%6==5), "lower-bound simplification")
        require(best<=comb(m,2)-m//2,"degree interval")


def main():
    six_check()
    pair_checks()
    small_sets()
    print("Finite growth checks passed. They do not establish the general rank theorem.")


if __name__=="__main__":
    main()
