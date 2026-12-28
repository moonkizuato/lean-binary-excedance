"""Exact finite cross-checks for profiles, one-row edits and disjoint triples."""
from collections import Counter
from csv import reader, writer
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from pathlib import Path
import argparse
import sys

sys.dont_write_bytecode = True
from verify import ROOT, blocks, check_basis, det, literal, require

HEADER = ["arity","weights","rigid","canonical","changed_indices_0_based",
          "alternative_codes","generated","distinct_trailing_runs"]


def trailing(x):
    return ((x+1)&-(x+1)).bit_length()-1


def canonical(i,w):
    # A numerical formula different from concatenating binary strings.
    return (1<<(w+1))-(1<<i)-1


def weight_vector(w):
    return tuple(sorted(x.bit_count() for x in w))


def catalogue(m):
    # Direct enumeration of the possible final runs. This does not use
    # the sorted profile condition or recursion for the Catalan numbers.
    aligned=Counter()
    for values in product(*(range(i,m) for i in range(m))):
        w=tuple(canonical(i,h) for i,h in enumerate(values))
        require(tuple(map(trailing,w))==tuple(range(m)), "trailing index")
        require(tuple(x.bit_count() for x in w)==values,"assigned weights")
        require(max(w)<2**m,"aligned length")
        matrix=[blocks(x,m) for x in w]
        require(abs(det(matrix))==1,"factorial family")
        aligned[tuple(sorted(values))]+=1
    require(sum(aligned.values())==factorial(m),"factorial count")
    return aligned


def cuts(b):
    end=-1
    for i,w in enumerate(b):
        if i==w:
            yield end+1,i
            end=i
    require(end==len(b)-1,"missing last cut")


def sparse(b):
    base=tuple(canonical(i,x) for i,x in enumerate(b))
    changes={}
    for start,last in cuts(b):
        if last-start<2:
            continue
        i=last-2
        w=b[i]
        require(b[i+1:i+3]==(last,last) and w in (last-1,last),"last three")
        triple=(2,5,3) if w==last-1 else (6,5,3)
        require(base[i:i+3]==tuple(((x+1)<<i)-1 for x in triple),"local triple")
        changes[i+1]=((7 if w==last-1 else 11)<<i)-1
    return base,changes


def check_variants(b,base,changes):
    groups=set()
    for mask in product((False,True),repeat=len(changes)):
        x=list(base)
        for use,(i,y) in zip(mask,changes.items()):
            if use:
                x[i]=y
                require(y.bit_length()-y.bit_count()<=2,"too many zero bits")
        require(tuple(a.bit_count() for a in x)==b,"wrong weight assignment")
        require(max(x)<2**(len(b)+1),"m+1 exceeded")
        require(sum(i!=j for i,j in zip(base,x))==sum(mask),"changed rows")
        check_basis(x)
        groups.add(tuple(sorted(x)))
    require(len(groups)==2**len(changes),"orbit collision")
    return groups


def direct_by_weight(m):
    # Counts from witnesses can only certify a lower bound in arity four.
    if m not in (3,4):
        return None
    args=("Triples","catalogue") if m==3 else ("Four","examples4")
    return Counter(weight_vector(w) for w in literal(*args))


def words(v):
    return ' '.join(map(str,v))


def data():
    total=gen=singles=0
    fib,nextfib=1,1
    for m in range(1,9):
        fib,nextfib=nextfib,fib+nextfib
        aligned=catalogue(m)
        count=rigid=expanded=0
        book=direct_by_weight(m)
        for b in combinations_with_replacement(range(m),m):
            if any(w<i for i,w in enumerate(b)):
                require(b not in aligned,"impossible profile in the catalogue")
                continue
            base,delta=sparse(b)
            num=prod(w-i+1 for i,w in enumerate(b))
            den=prod(factorial(n) for n in Counter(b).values())
            require(den*aligned[b]==num,"multiplicity of a profile")
            tiled=all(j-i<=1 for i,j in cuts(b))
            require(tiled==(not delta),"tiling criterion")
            found=check_variants(b,base,delta)
            if book is not None:
                require((book[b]==1)==tiled,"catalogue multiplicity")
                args=("Triples","catalogue") if m==3 else ("Four","examples4")
                witnessed={tuple(sorted(w)) for w in literal(*args)}
                require(found<=witnessed,"constructed short witnesses missing")
            if b==(m-1,)*m and m>=3:
                require(len(found)==2 and sum(max(w)<2**m for w in found)==1,
                        "sharpness example")
            count+=1
            expanded+=len(found)
            rigid+=tiled
            yield [str(m),words(b),str(int(tiled)),words(base),words(delta),words(delta.values()),
                   str(len(found)),str(aligned[b])]
        require(len(aligned)==count==comb(2*m,m)//(m+1),"Catalan count")
        require(rigid==fib,"Fibonacci count")
        print(f"m={m}: {count} profiles, {rigid} rigid, {count-rigid} multiple, "
              f"{expanded} block variants, {sum(aligned.values())} aligned sets")
        total+=count
        gen+=expanded
        singles+=rigid
    print(f"Confirmed {total} profiles, {singles} rigid profiles and {gen} block variants.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,help="write a new CSV copy to a fresh path")
    target=parser.parse_args().output
    grid=[HEADER,*list(data())]
    if target is None:
        with (ROOT/"evidence"/"profiles.csv").open(encoding="utf-8-sig",newline="") as f:
            require(list(reader(f))==grid,"CSV is inconsistent with independent enumeration")
        print("Profile table matches, including all changed positions and witness codes.")
    else:
        with target.open("x",encoding="utf-8",newline="") as f:
            writer(f,lineterminator="\n").writerows(grid)


if __name__=="__main__":
    main()
