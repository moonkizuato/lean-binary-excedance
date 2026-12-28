"""Independent ordinary-coefficient sieve for the last three columns.

The arithmetic uses arbitrary-precision integers, with no gap length limit.
There is an optional extra test at height six. The Lean driver is at height
five and suffices for the four six-word catalogues.
"""
import argparse
import csv
from functools import lru_cache
from itertools import product
from math import comb, gcd
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
from verify import ROOT, require, check_basis, literal, blocks, det
from profiles import weight_vector, trailing, words

# L is the period, H is the start of the periodic range, q is the modulus.
STEPS = [(1,1,2),(2,1,6),(4,1,30),(4,4,48),(12,4,819),(36,4,18981),
         (72,5,2336),(144,6,1088),(432,6,3822957),(864,7,12416),
         (1728,8,28508416),(5184,8,133209859689)]
FIELDS = ['weights','number','codes','bits','max_bits','det_T','det_B','distinct_tails']
MIXED = (1,2,2)
EQUAL = (2,2,2)
EXTRA = ((9,7,22),(9,7,38))


def multiply(a,b,m):
    return tuple(tuple(sum(x*y for x,y in zip(row,column))%m
                       for column in zip(*b)) for row in a)


@lru_cache(None)
def operator(k,g,m):
    """Leading three ordinary coefficients, highest degree first, after g zeros."""
    if g==0:
        return ((1,0,0),(0,1,0),(0,0,1))
    if g==1:
        raw=((k+1,0,0),(comb(k+1,2),k,0),(comb(k+1,3),comb(k,2),k-1))
        return tuple(tuple(x%m for x in row) for row in raw)
    w=operator(k,g//2,m)
    w=multiply(w,w,m)
    return multiply(operator(k,1,m),w,m) if g%2 else w


def ordinary(gaps,m):
    a,b,c=1,0,0
    for k,g in enumerate(gaps,1):
        # Appending a one shifts degrees and leaves the leading coefficients.
        if g:
            u,v,w=operator(k,g,m)
            a,b,c=u[0]*a%m,(v[0]*a+v[1]*b)%m,(w[0]*a+w[1]*b+w[2]*c)%m
    return a,b,c


def gapcode(gaps):
    x=0
    for g in gaps:
        x=(2*x+1)<<g
    return x


def check_terminal(height,mixed,current,cut):
    if not mixed:
        require(not current,"equal obstruction survives")
        return
    extras=set()
    free=0
    inherited=0
    for triple in current:
        # In both types each of the last height-2 gaps must be zero for
        # the triple to descend all the way to the catalogue at height two.
        if all(not any(g[-(height-2):]) for g in triple):
            inherited+=1
            free+=any(max(g)>=cut for g in triple)
        else:
            require(all(max(g)<cut for g in triple),"unresolved mixed class")
            extras.add(tuple(sorted(map(gapcode,triple))))
    expected={tuple(sorted(((x+1)<<(height-3))-1 for x in w)) for w in EXTRA}
    require(extras==expected and len(current)==inherited+2, "two exceptional triples")
    print(f"Mixed terminal classes at height {height}: {inherited} inherited "
          f"({free} with free coordinates), {len(extras)} isolated extras.")


def run(height,mixed,steps=STEPS):
    current=[((0,)*(height-int(mixed)),(0,)*height,(0,)*height)]
    period,cut=1,0
    lengths=[]
    for P,H,M in steps:
        require(P%period==0 and H>=cut and H>0 and M>1, "unrelated period or cutoff")
        for k in range(1,height+1):
            require(operator(k,H+P,M)==operator(k,H,M),f"operator period at {k}")
        @lru_cache(32768)
        def expand(row):
            rows=[]
            for v in product(*([a] if a<cut else range(a,H+P,period) for a in row)):
                a,b,c=ordinary(v,M)
                if len(v)<height:
                    a,b,c=0,a,b
                # A common prime divisor with the modulus precludes a unit.
                if gcd(M,a,b,c)==1:
                    rows.append((v,a,b,c))
            return rows
        nxt=[]
        # Changing from B to R reverses orientation for three equal
        # weights. For a lighter first row the second sign cancels it.
        sign=1 if mixed else -1
        for xs,ys,zs in current:
            Y,Z=expand(ys),expand(zs)
            for x,a,b,c in expand(xs):
                if not mixed and not any(x[2:]):
                    continue
                for y,d,e,f in Y:
                    u,v,w=b*f-c*e,c*d-a*f,a*e-b*d
                    for z,i,j,k in Z:
                        if (u*i+v*j+w*k-sign)%M==0:
                            nxt.append((x,y,z))
        expand.cache_clear()
        period,cut=P,H
        current=nxt
        lengths.append(len(current))
    check_terminal(height,mixed,current,cut)
    return lengths


def transcript(height):
    a,b=run(height,False),run(height,True)
    lines=['stage,period,cutoff,modulus,equal,mixed']
    for i,((P,H,M),x,y) in enumerate(zip(STEPS,a,b,strict=True),1):
        lines.append(f"{i},{P},{H},{M},{x},{y}")
    return lines


def compare_lean(lines,path):
    raw=path.read_bytes()
    codec='utf-16' if raw.startswith((b'\xff\xfe',b'\xfe\xff')) else 'utf-8-sig'
    saved=raw.decode(codec).splitlines()
    require(saved==lines+['cleared = true','checkedMix = true'],"Lean transcript differs")


def compare_cpp(tables):
    """Compare independent block-coordinate counts in a temporary build."""
    with TemporaryDirectory() as td:
        exe=Path(td)/('top-three.exe' if sys.platform=='win32' else 'top-three')
        source=Path(__file__).with_suffix('.cpp')
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-pedantic',
                        str(source),'-o',str(exe)],check=True)
        for h,table in tables.items():
            args=[str(exe)]+(['--height-six'] if h==6 else [])
            raw=subprocess.run(args,check=True,stdout=subprocess.PIPE,text=True)
            require(raw.stdout.splitlines()==table,f"C++ transcript differs at height {h}")
            print(f"Height {h}: C++ block coordinates agree at every stage.")


def lifted(w,j):
    return tuple(((x+1)<<j)-1 for x in w)


def bottom():
    data={MIXED:[],EQUAL:[]}
    for w in literal('Triples','catalogue'):
        b=weight_vector(w)
        if b in data:
            data[b].append(tuple(sorted(w,key=int.bit_count)))
    require([len(data[p]) for p in (MIXED,EQUAL)]==[6,7],"bottom counts")
    return data


def complete():
    """All 195 sets. Within each equal weight the smaller code comes first."""
    data=bottom()
    for low,high in product((MIXED,EQUAL),repeat=2):
        b=low+tuple(x+3 for x in high)
        last=[lifted(w,3) for w in data[high]]
        if high==MIXED:
            last.extend(lifted(w,2) for w in EXTRA)
        records=[]
        for u,v in product(data[low],last):
            w=tuple(sorted(u+v,key=lambda t:(t.bit_count(),t)))
            require(weight_vector(w)==b,"changed weight profile")
            ta,tb=check_basis(w)
            minor=det([blocks(x,6)[3:] for x in v])
            require(abs(minor)==1,"local determinant")
            aligned=int(len(set(map(trailing,w)))==6)
            records.append((max(w).bit_length(),w,ta,tb,aligned))
        records.sort()
        n=len(records)
        require(len({frozenset(z[1]) for z in records})==n,"identical sets")
        counts=[sum(item[0]<=L for item in records) for L in range(6,12)]
        target={42:[6,24,30,36,36,42],49:[6,24,35,42,42,49],
                48:[30,42,48,48,48,48],56:[30,42,56,56,56,56]}
        require(counts==target[n] and min(r[0] for r in records)==6,"length counts")
        print(f"{words(b)}: {n} sets, counts at 6..11 bits {counts}")
        for idx,(size,w,ta,tb,aligned) in enumerate(records,1):
            yield [words(b),str(idx),words(w),' '.join(bin(x)[2:] for x in w),
                   str(size),str(ta),str(tb),str(aligned)]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',type=Path,help="save the complete six-word lists at a new path")
    p.add_argument('--lean',type=Path,default=ROOT/'evidence/lean-six.log')
    p.add_argument('--height-six',action='store_true',help="also compute height six")
    p.add_argument('--cpp',action='store_true',help="compare the C++17 implementation using g++")
    args=p.parse_args()
    lines=transcript(5)
    compare_lean(lines,args.lean)
    print('Height five, exact agreement with both Lean checks in all twelve stages.')
    print(*lines,sep='\n')
    rows=[FIELDS,*complete()]
    require(len(rows)==196,"wrong total")
    if args.write:
        with args.write.open('x',encoding='utf-8',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(rows)
    else:
        with (ROOT/'evidence/exact-six.csv').open(encoding='utf-8-sig',newline='') as f:
            require(list(csv.reader(f))==rows,"six-word CSV differs")
    tables={5:lines}
    if args.height_six:
        print("Height six, supplementary computation outside Lean.")
        tables[6]=transcript(6)
        print(*tables[6],sep='\n')
    if args.cpp:
        compare_cpp(tables)


if __name__=='__main__':
    main()
