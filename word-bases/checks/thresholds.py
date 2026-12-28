"""Independent multiplicity and length checks for sorted profiles."""
import argparse
import csv
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import sys

sys.dont_write_bytecode=True
from verify import ROOT, check_basis, literal, require
from profiles import cuts, canonical, weight_vector, words

HEADER=['arity','weights','class','examples','first_seven_max_bits','all_sets_sha256']
EXCESS=(0,1,1,1,2,3,5)
FOUR=((0,9,7,22),(1,6,7,11),(6,10,7,11))
TRIPLES=defaultdict(list)
for w in literal('Triples','catalogue'):
    TRIPLES[weight_vector(w)].append(tuple(sorted(w,key=int.bit_count)))
CATALOGUES={3:{tuple(sorted(w)) for w in literal('Triples','catalogue')},
            4:{tuple(sorted(w)) for w in literal('Four','examples4')}}


def family(b):
    """Use the complete triple catalogue and independent Cartesian products."""
    pieces=list(cuts(b))
    live=[end-2 for start,end in pieces if end-start>=2]
    fixed=tuple(canonical(i,t) for i,t in enumerate(b))
    triples=[TRIPLES[tuple(t-k for t in b[k:k+3])] for k in live]
    for choice in product(*triples):
        row=list(fixed)
        for k,small in zip(live,choice):
            row[k:k+3]=[(v+1)*2**k-1 for v in small]
        yield tuple(row)
    if len(live)==1 and len(triples[0])==6 and live[0]>0:
        k=live[0]-1
        yield fixed[:k]+tuple((v+1)*2**k-1 for v in FOUR[b[k]-k])+fixed[k+4:]


def signature(seen):
    # ASCII, numeric sort within a set and lexicographic sort of joined strings.
    text='\n'.join(sorted(words(w) for w in seen))
    return sha256(text.encode('ascii')).hexdigest()


def counts(end):
    """Expected totals from a first-piece decomposition, without enumerating words."""
    cat=[comb(2*m,m)//(m+1) for m in range(end+1)]
    rigid=[1,1]
    for m in range(2,end+1):
        rigid.append(rigid[-1]+rigid[-2])
    products=[1]
    for m in range(1,end+1):
        # Of the C_(k-1) long pieces, C_(k-2) have the mixed final triple.
        products.append(sum((1 if k<=2 else 7*cat[k-1]-cat[k-2])*products[m-k]
                            for k in range(1,m+1)))
        six=rigid[m-3] if m>=3 else 0
        # A single long piece with a mixed end, and only tiles on either side.
        # Exactly the six-solution profiles cannot acquire a seventh example.
        seventh=sum(cat[k-2]*sum(rigid[i]*rigid[m-k-i] for i in range(m-k+1))
                    for k in range(3,m+1))-six
        yield (m,cat[m],rigid[m],six,cat[m]-rigid[m]-six,products[m]+seventh)


def inspect(b):
    pieces=list(cuts(b))
    long=[(i,j) for i,j in pieces if j-i>=2]
    kind='1' if not long else '6' if long==[(0,2)] and b[0]==1 else '7+'
    seen=set()
    sizes=[]
    for w in family(b):
        require(tuple(map(int.bit_count,w))==b,"weights changed")
        check_basis(w)
        key=tuple(sorted(w))
        require(key not in seen,"duplicate after forgetting order")
        seen.add(key)
        sizes.append(max(w).bit_length())
    sizes.sort()
    m=len(b)
    require(len(seen)==int(kind) if kind!='7+' else len(seen)>=7,"profile class")
    require(all(s<=m+d for s,d in zip(sizes,EXCESS)),"failed witness deadline")
    require(max(sizes)<=m+5,"long word in product")
    if m in CATALOGUES:
        known={w for w in CATALOGUES[m] if weight_vector(w)==b}
        require(seen<=known,"missing from small catalogues")
        if m==3 or kind!='7+':
            require(seen==known,"exact classification disagrees with catalogue")
    return kind,len(seen),sizes[:7],signature(seen)


def data():
    require(sorted(max(w).bit_length() for w in TRIPLES[2,2,2])==
            [3+d for d in EXCESS],"sharpness")
    require([check_basis(w)[1] for w in FOUR]==[-1,-1,1],"four-word signs")
    with (ROOT/'evidence'/'profiles.csv').open(encoding='utf-8-sig',newline='') as f:
        profiles=[tuple(map(int,row['weights'].split())) for row in csv.DictReader(f)]
    require(len(profiles)==len(set(profiles))==2055,"input profiles")
    for m,count,one,six,seven,total in counts(8):
        tally=Counter()
        generated=0
        for b in (row for row in profiles if len(row)==m):
            kind,n,sizes,digest=inspect(b)
            tally[kind]+=1
            generated+=n
            yield [str(m),words(b),kind,str(n),words(sizes),digest]
        require((tally['1'],tally['6'],tally['7+'],sum(tally.values()),generated)==
                (one,six,seven,count,total),"wrong profile totals")
        print(f"m={m}: {one} unique, {six} exactly six, {seven} at least seven, {total} example{'s' if total!=1 else ''}.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,help='write CSV only to a fresh destination')
    dest=parser.parse_args().output
    grid=[HEADER,*data()]
    if dest is not None:
        with dest.open('x',encoding='utf-8',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(grid)
    else:
        with (ROOT/'evidence'/'thresholds.csv').open(encoding='utf-8-sig',newline='') as f:
            require(list(csv.reader(f))==grid,"threshold table disagrees")
    print('All 2,055 profiles through arity eight and 21,488 distinct examples checked.')
    print('The threshold bounds are sharp for the uniform triple.')
    print('Predicted full explorer total through arity twelve:',sum(q[-1] for q in counts(12)))


if __name__=='__main__':
    main()
