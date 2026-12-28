"""Integer/rational verification for the word-basis certificates (Python 3.10+).

Use --cpp to rebuild the complete initial sieve and --rust to run the
second implementation. No compilers are needed to check the stored output,
the dominance eliminations and all successive divisibility certificates.
"""
import argparse
import ast
import json
import math
import os
import shutil
import subprocess
import tempfile
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
H, L = 9, 51840
NAMES = [
    (-1, "A C0 0A0 B01"),
    (-1, "B00 0C0 1B0 B01"),
    (-1, "B1 B00 0C0 1B0"),
    (1, "C B00 0C0 1B0"),
    (-1, "A C0 0A0 B0C"),
    (-1, "B1 0C0 1B0 B0B"),
    (1, "C 0C0 1B0 B0B"),
    (1, "A 0C0 AD0 D0A"),
    (1, "CB 0D0 1C0 A0A"),
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def word(n):
    return f"{n:b}" if n else ""


def code(gaps):
    n = 0
    for g in gaps:
        n = (2*n + 1) << g
    return n


def triangle(n, m):
    # Original T coordinates. Include the last zero column in each update.
    width=max(m,n.bit_count()+1)
    v = [1] + [0]*width
    for d in word(n):
        if d == "1":
            v = [v[0]] + [v[j-1] + (j+1)*v[j] for j in range(1, width)] + [0]
        else:
            v = [(j+1)*(v[j]+(j+2)*v[j+1]) for j in range(width)] + [0]
    return v[:m]


def blocks(n, m):
    v = [1] + [0]*(m-1)
    for d in word(n):
        v = [1] + [(j+1)*v[j] + int(d)*v[j-1] for j in range(1, m)]
    return v


def det(matrix):
    # Bareiss elimination over Z, with row pivoting and checked divisions.
    a = [row[:] for row in matrix]
    n = len(a)
    sign, den = 1, 1
    for j in range(n-1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j+1, n):
            for k in range(j+1, n):
                x = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                a[i][k], r = divmod(x, den)
                require(r == 0, "inexact Bareiss division")
        den = a[j][j]
    return sign*a[-1][-1]


def check_basis(w):
    m = len(w)
    require(len(set(w)) == m and max(n.bit_count() for n in w) < m, "weight or repetition")
    a = det([triangle(n, m) for n in w])
    b = det([blocks(n, m) for n in w])
    require(abs(a) == abs(b) == 1, "non-unit example")
    return a, b


def literal(module, name):
    s = (ROOT / "lean" / "WordBases" / f"{module}.lean").read_text(encoding="utf-8-sig")
    s = s.split(f"def {name} : List ", 1)[1].split(":=", 1)[1].split("]", 1)[0]
    return ast.literal_eval(s.strip()+"]")


def catalogue(module, name, n):
    rows = literal(module, name)
    for w in rows:
        check_basis(w)
    unique = {tuple(sorted(w)) for w in rows}
    require(len(unique) == len(rows) == n, "wrong number of unordered examples")
    return unique


def triples():
    table = catalogue("Triples", "catalogue", 16)
    h, period, pool = 0, 1, [(0, 0, 0, 0)]
    for cut, step, extra, mod, tried, count in [
        (4, 2, 4, 24, 1296, 135), (5, 2, 1, 240, 765, 94),
        (5, 3, 0, 65520, 1174, 35), (7, 4, 1, 432169920, 1038, 14),
        (8, 2, 1, 166817589120, 32, 10),
    ]:
        require(cut <= h + period*extra, "incomplete lift")
        for b in (2, 3):
            require(pow(b, cut-1, mod) == pow(b, cut-1+period*step, mod), "period")
        def lift(v):
            if v < h:
                return (v,)
            return tuple(v + i*period for i in range(step + (extra if v < cut else 0)))
        after, total = [], 0
        for box in pool:
            for a, b, v, c in product(*(lift(x) for x in box)):
                total += 1
                p = (1 << (a-1)) if a else 0
                q = (1 << (v-1)) if v else 0
                x0, y0 = 2*p+1, p
                x1, y1 = 3 << (b+1), 3**(b+1)
                x2, y2 = (2*q+1) << (c+1), q*3**(c+1)
                area = (x1-x0)*(y2-y0) - (x2-x0)*(y1-y0)
                if area % mod in (1, mod-1):
                    after.append((a, b, v, c))
        require((total, len(after)) == (tried, count), f"triple stage {mod}: {total}/{len(after)}")
        pool, h, period = after, cut, period*step
    require(pool == literal("Sieve", "answers") and max(map(max, pool)) < h, "unresolved triple")
    hits = {(x, 3, z) for x in (1, 5) for z in (0, 2, 6)}
    for a, b, v, c in pool:
        hits.add((1 + ((1 << a) if a else 0), 3 << (b+1), (1 + ((1 << v) if v else 0)) << (c+1)))
    require({tuple(sorted(w)) for w in hits} == table, "triple catalogue")
    print("m=3: all five sieve stages, 10 isolated + 6 edge, 16 distinct triples")


def parse(text):
    seen = set()
    for line in text.splitlines():
        sign, *cols = line.split()
        require(sign in ("1", "-1") and len(cols) == 4, "malformed row")
        words = []
        for col in cols:
            h, *g = map(int, col.split(","))
            require(0 <= h <= 3 and h == len(g), "weight")
            require(all(0 <= a < H+L for a in g), "residue out of range")
            words.append(tuple(g))
        item = (int(sign), tuple(words))
        require(item not in seen, "duplicate class")
        seen.add(item)
    require(len(seen) == 209, "expected 209 classes")
    return seen


def rebuild(stored, rust):
    with tempfile.TemporaryDirectory(prefix="check-words-") as folder:
        exe = Path(folder) / ("test.exe" if os.name == "nt" else "test")
        if rust:
            cmd = ["rustc", "--edition", "2021", "-C", "opt-level=3", "-C",
                   "overflow-checks=yes", "-D", "warnings", str(HERE/"crosscheck.rs")]
        else:
            compiler = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
            require(compiler, "set CXX to a C++17 compiler")
            cmd = [compiler, "-std=c++17", "-O3", "-Wall", "-Wextra", "-pedantic", str(HERE/"sieve4.cpp")]
        subprocess.run(cmd + ["-o", str(exe)], check=True)
        out = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
        require(parse(out.stdout) == stored, "different reduced sets")
        print(out.stderr.rstrip())
        print(("Rust" if rust else "C++") + ": all 209 signed classes agree")


def polynomial(sign, w):
    # Expand det(B) - sign by endpoint permutations. Choose the positions
    # of the one-bits at which the state increases by 1. On each other
    # one-bit the multiplicity is the current number of blocks.
    offsets = [a-L for g in w for a in g if a >= H]
    require(all(-6 <= a <= 5 for a in offsets), "offset outside certificate")
    f = Counter({(1,)*len(offsets): Q(-sign)})
    for perm in permutations(range(4)):
        inv = sum(x > y for x, y in combinations(perm, 2))
        choices = [combinations(range(len(g)), k) for g, k in zip(w, perm)]
        for paths in product(*choices):
            coeff = Q((-1)**inv)
            bases = []
            for gaps, jumps in zip(w, paths):
                b = 1
                for i, a in enumerate(gaps):
                    if i in jumps:
                        b += 1
                    else:
                        coeff *= b
                    if a < H:
                        coeff *= b**a
                    else:
                        coeff *= Q(b)**(a-L)
                        bases.append(b)
            f[tuple(bases)] += coeff
    f = {u: x for u, x in sorted(f.items()) if x}
    den = math.lcm(*(x.denominator for x in f.values()))
    require(math.gcd(den, 6**10) == den, "denominator check")
    return {u: int(x*den) for u, x in f.items()}, den


def maxima(f):
    return {u: c for u, c in f.items() if not any(
        u != v and all(a <= b for a, b in zip(u, v)) for v in f)}


def label(w):
    return " ".join("".join(str(a) if a < H else chr(66+a-L) for a in g) or "-" for g in w)


def classify(stored):
    actual = set()
    single = 0
    polys = {}
    for sign, w in sorted(stored):
        if all(a < H for g in w for a in g):
            nums = tuple(map(code, w))
            _, b = check_basis(nums)
            require(b == sign, "fixed sign")
            actual.add(tuple(sorted(nums)))
            continue
        f, den = polynomial(sign, w)
        require(0 < sum(map(abs, f.values())) <= 10**5, "coefficient bound")
        top = maxima(f)
        # For positive multiples >= L each other term loses at least (4/3)^L.
        if len(top) == 1:
            single += 1
            continue
        k = NAMES.index((sign, label(w)))+1
        require(k not in polys, "duplicate exceptional shape")
        polys[k] = f, den
    require(len(actual) == 130 and single == 70 and len(polys) == 9, "partition")
    require(actual == catalogue("Four", "examples4", 130), "m=4 Lean list")
    require((4**50) > 10**5 * (3**50) and L > 50, "leading term")
    print("m=4: 130 fixed, 70 excluded by one maximal term, 9 mixed classes")
    print("largest fixed code:", max(map(max,actual)))
    return [polys[k] for k in range(1, 10)]


def table(f, powers, q):
    # Tensor evaluation. This is independent of the row-recurrence
    # program used to find the moduli. The last coordinate varies fastest.
    if not f[0][0]:
        return [sum(v for _, v in f) % q]
    groups = {}
    for u, v in f:
        groups.setdefault(u[0], []).append((u[1:], v))
    parts = [(a, table(g, powers, q)) for a, g in groups.items()]
    n = len(parts[0][1])
    output = []
    for scale in powers:
        acc = [0]*n
        for a, xs in parts:
            s = scale[a]
            for i, x in enumerate(xs):
                acc[i] += x*s
        output.extend(v % q for v in acc)
    return output


def evaluate(f, z, powers, q):
    return sum(v*math.prod(powers[j][b] for b,j in zip(u,z)) for u,v in f.items()) % q


def lift_all(polys):
    cert = json.loads((HERE/"ladder.json").read_text(encoding="utf-8-sig"))
    require(len(cert) == 560, "incomplete divisibility certificate")
    period, total = L, 0
    for index, (factor, moduli) in enumerate(cert, 1):
        require(factor in (2,3,5,7) and moduli, "invalid lift")
        matrices = []
        for q in moduli:
            require(q >= 5 and math.gcd(q,6)==1, "modulus")
            p, r = pow(2, period, q), pow(3, period, q)
            require(pow(p, factor, q)==pow(r, factor, q)==1, "invalid order")
            matrices.append([(0, 1, pow(p,j,q), pow(r,j,q), pow(p,2*j,q)) for j in range(factor)])
        for no, (f, den) in enumerate(polys, 1):
            require(all(math.gcd(den, q)==1 for q in moduli), "denominator")
            k = len(next(iter(f)))
            vals = table(list(f.items()), matrices[0], moduli[0])
            require(len(vals)==factor**k and vals[0]==0, "grid")
            total += len(vals)-1
            for index1 in range(1,len(vals)):
                if vals[index1] != 0:
                    continue
                z = [index1 // (factor**i) % factor for i in reversed(range(k))]
                require(any(evaluate(f,z,p,q) for p,q in zip(matrices[1:],moduli[1:])),
                        f"unresolved: step {index}, shape {no}, residue {z}")
        period *= factor
    require(period >= 10**250 + 100, "period too short")
    print(f"m=4: {len(cert)} lifts, {total} nonzero residue vectors excluded")
    print(f"final period = {period}")
    print("Only the 130 listed examples have every word of length <= 10^250.")
    return period


def analytic_inputs(polys):
    # Index every zero-sum subset of the maximal terms for the proof on page 11.
    expected = {
        6: [(3,4)],
        7: [(1,2,5), (1,2,3,6)],
        9: [(1,2,4), (6,7,9), (1,8,9,10), (1,2,4,6,7,9)],
    }
    for i,(f,den) in enumerate(polys,1):
        top = maxima(f)
        groups = [j for d in range(1,len(top)+1) for j in combinations(range(1,len(top)+1),d)
                  if sum(list(top.values())[r-1] for r in j)==0]
        require(groups==expected.get(i,[]), f"zero subsets, case {i}")
        qs = {tuple(j for j,b in enumerate(u) if b==3) for u in top}
        if i < 9:
            require(len(qs)<=2, "too many centers")
        print(f"T{i}", " ".join(f"{Q(c,den)}@{''.join(map(str,u))}" for u,c in top.items()))



def powers23(u):
    return (tuple(b//2 if b%2==0 else 0 for b in u),
            tuple(int(b==3) for b in u))


def shape9_test(f,den):
    # Verify the five paired forms in the analytical proof.
    top = sorted(maxima(f))
    labels = [(0,1),(2,3),(4,6),(5,8),(7,9)]
    def expected(x):
        a,b,c,d,e,z=x
        p,t=max(c,d),min(c,d)
        common=sum(x)+z
        return [(common-p-a-b,p), (common-p-t,p), (common-b-t,b),
                (common-b-p-t-z,b+p), (common-b-p-e-2*z,b+p)]
    # On each cone c<=d and d<=c, check on an integer basis.
    for j in (2,3):
        for t in range(6):
            x=[int(i==t) for i in range(6)]
            if t==5-j:
                x[j]=1
            for (i,k),target in zip(labels,expected(x)):
                pairs=[]
                for h in (i,k):
                    p,q=powers23(top[h])
                    pairs.append((sum(a*b for a,b in zip(p,x)),sum(a*b for a,b in zip(q,x))))
                winner=pairs[0 if j==3 else 1]
                require(winner==target,"case 9 center")
                for a,b in pairs:
                    # A pair member can lose h*|C-D|, alpha*|C-D| or |C-D|.
                    diff=tuple(w-v for w,v in zip(winner,(a,b)))
                    d=abs(x[2]-x[3])
                    require(diff in ((0,0),(-d,d),(0,d),(d,0)),"case 9 pair comparison")
    require(den==8,"case 9 normalization")


def residual(f,den):
    # Case 6 in the text. Columns 3 and 4 of the list of maximal
    # monomials cancel if B=D+2E. Write A=B+P and C=B+Q.
    require(den == 1, "residual normalization")
    def merge(v):
        a,b,c,d,e=v
        return a,c,a+b+c+d,2*(a+b+c)+e
    out=Counter()
    for u,v in f.items():
        p,q=map(merge,powers23(u))
        require(max(p+q)<=6, "residual exponent bound")
        out[tuple(2**a*3**b for a,b in zip(p,q))]+=v
    out={u:c for u,c in out.items() if c}
    top=maxima(out)
    require(top=={(1,3,12,144):72,(2,3,12,108):40,(2,2,12,144):-30},"residual maxima")
    require(sum(map(abs,out.values()))<=10**5, "residual size")
    def v3(n):
        return sum(n % 3**j==0 for j in range(1,6))
    total=0
    for u,c in out.items():
        # |v3(x) - v3(y)| <= 10 log_2(y/x) for comparable bases.
        for v in top:
            if all(a<=b for a,b in zip(u,v)):
                require(all(2**abs(v3(a)-v3(b))*a**10 <= b**10 for a,b in zip(u,v)),
                        "3-exponent distance")
        a,b,d,e=u
        if d==12:
            require(e%36 == 0 and e//36 in (2,3,4), "leading D coefficient")
            # All variables are positive multiples of 54. Nonunits here
            # are divisible by 3 and already zero modulo 81.
            total+=c*pow(a,54,81)*pow(b,54,81)*pow(e//36,54,81)
        elif d==8:
            require(a<=2 and b<=2 and e<=64,"base 8 bound")
        else:
            require(d<=6 and a<=2 and b<=3 and e<=144,"smaller D bound")
    require(L%54==0 and total%81==(-108)%81!=0,"nonvanishing mod 81")
    require(2**15849 < 3**10000 < 2**15850, "log estimate")
    # log_2(16/9) < 0.84, so D>=4E makes both tails negligible.
    require(16**100 < 9**100 * 2**84, "base 8 estimate")
    require(42+72+84 < 4*58 and 4200+72*159+20000 < 40000, "D cutoff")
    print(f"Residual: {len(out)} terms, 3 maximal, D coefficient nonzero after division mod 81")
    return out



def uniform_cases(stored):
    """The entire equal-weight upper bound uses just the short sieve."""
    for filename,field,n in [("Triples","catalogue",7),("Four","examples4",21)]:
        rows=literal(filename,field)
        subset=[w for w in rows if all(x.bit_count()==len(w)-1 for x in w)]
        require(len(subset)==n,"single-weight count")
    uniform=[(s,w) for s,w in stored if all(len(g)==3 for g in w)]
    fixed=set()
    simple,mixed=0,0
    for s,w in uniform:
        if all(a<H for g in w for a in g):
            fixed.add(tuple(sorted(map(code,w))))
            continue
        f,den=polynomial(s,w)
        require(sum(map(abs,f.values()))<=10**5,"single-weight coefficient size")
        m=maxima(f)
        if len(m)==1:
            simple+=1
            continue
        mixed+=1
        require((s,label(w)) == NAMES[1] and den==1,"unexpected exceptional case")
        require(m=={(1,2,3,2):24,(1,3,2,2):-30,(2,1,3,2):-8,(2,3,1,2):12},
                "four leading terms")
        # After removing 2^D, order by B versus C and compare the remaining
        # powers of two. Strict comparisons lose >=(3/2)^L or >=2^L.
        # For B=C the coefficients are -6 and 4.
        for x,y in [(-30,12),(24,-8),(24-30,-8+12)]:
            require(x and y and x+y,"a possible leading tie")
    require(fixed=={tuple(sorted(w)) for w in subset},"uniform catalogue")
    require((len(uniform),len(fixed),simple,mixed)==(37,21,15,1),"uniform census")
    require((4**50)>10**5*(3**50) and L>50,"separation")
    print("one weight: arity 3 has 7. Arity 4 has 37 classes = 21 fixed + 15 dominated + 1 comparison.")


def check_products():
    def stretch(t):
        return [32*(1<<t)+22,27,29,30,58]
    samples=set()
    for t in (0,1,2,3,8,33,97,255,1024):
        u=stretch(t)
        p=1<<t
        require(blocks(u[0],5)==[1,22+32*p,33+141*p,8+100*p,15*p],"moving row")
        a,b=check_basis(u)
        require(b==-1,"uniform signed volume")
        for size in range(5,12):
            require(all(x.bit_count()==size-1 for x in u),"uniform lift weights")
            require(check_basis(u)[0]==a,"uniform lift sign")
            marker=frozenset(u)
            require(marker not in samples,"repeated lift")
            samples.add(marker)
            u=[2*((1<<size)-1)]+[2*x+1 for x in u]
    anchors=[blocks(i,5) for i in (27,29,30,58)]
    require([(-1)**j*det([r[:j]+r[j+1:] for r in anchors]) for j in range(5)]
            ==[20,-6,7,-15,47],"uniform cofactors")
    for u,v in product((0,1,7,50),repeat=2):
        x,y=stretch(u),stretch(v)
        joint=x+[((n+1)<<len(x))-1 for n in y]
        require(check_basis(joint)[0]==check_basis(x)[0]*check_basis(y)[0],"concatenation")
    print("uniform examples: 63 sets checked. Products: 16 pairs checked.")


def towers():
    for t in (0,1,2,7,10,31,63,127,512,2048):
        for k in (5,6,7,9):
            w = [2,(4 << t)+3,13,15,30]+[(1 << n)-1 for n in range(5,k)]
            a,_ = check_basis(w)
            require(a==-1, "tower sign")
    print("m>=5: 40 sample towers agree with the formal identity")




def log_enclosure(k,n=900):
    # 2 atanh(1/k) = log((k+1)/(k-1)). Bound the omitted positive terms
    # by replacing their odd denominators with 2*n+1 and summing a geometric tail.
    a=sum(Q(2,(2*j+1)*k**(2*j+1)) for j in range(n))
    tail=Q(2,(2*n+1)*(k*k-1)*k**(2*n-1))
    return a,a+tail


def spacing(period,polys,res):
    """Rational proof of the improved finite bound, independent of Matveev."""
    l3,u3=log_enclosure(2)
    l2,u2=log_enclosure(3)
    lo,hi=l3/u2,u3/l2
    # The search only proposes a rational. All that is needed is checked below.
    frac=lo.limit_denominator(period//48)
    p,v=frac.numerator,frac.denominator
    bound=10**498
    require(258*10**246 < v < 259*10**246,"size estimate for denominator")
    require(math.gcd(p,v)==1 and v>1 and v*48<=period,"denominator")
    require(frac-Q(1,v*v) < lo < hi < frac+Q(1,v*v),"logarithm enclosure")
    require(4*(bound+1) < period*v,"length bound")
    # In every top vector the exponent of 3 is a sum of at most two
    # prescribed multiples. In the residual equation it has the common
    # part B=D+2E and an additional 0, Q or Q+E.
    for f,_ in polys:
        require(all(t.count(3)<=2 for t in maxima(f)),"top 3-exponent")
        require(sum(map(abs,f.values()))<2**24,"separation coefficient bound")
    require(sum(map(abs,res.values()))<2**24,"residual coefficient bound")
    # 2^24 suffices for every strict loss from a dominated monomial.
    # A changed base is at most 144 in any term, including the residual.
    require(144**4096>2**24 * 143**4096 and period>4096,"strict base separation")
    print("Rational spacing numerator =",p)
    print("Rational spacing denominator =",v)
    print("Bound verified: for maximum word length <= 10^498 the list of 130 is complete.")



def direct_count(u,v):
    """Count the permutations for uv* directly by injective assignment.

    Row i may use columns strictly above i precisely at the one-bits.
    Sort the rows by the number of allowed columns, without changing
    the allowed sets. Distinct complete assignments are permutations.
    """
    pattern=word(u)+"".join("0" if b=="1" else "1" for b in reversed(word(v)))
    n=len(pattern)+1
    full=(1<<n)-1
    masks=[]
    for i,digit in enumerate(pattern+"0",1):
        lower=(1<<i)-1
        masks.append(full^lower if digit=="1" else lower)
    state={0:1}
    for mask in sorted(masks,key=int.bit_count):
        new={}
        for used,count in state.items():
            choices=mask & ~used
            while choices:
                bit=choices & -choices
                target=used|bit
                new[target]=new.get(target,0)+count
                choices-=bit
        state=new
    return state.get(full,0)


def direct_gram():
    from functools import lru_cache
    count=lru_cache(maxsize=None)(direct_count)
    cases=0
    longest=0
    for file,key,m,expected in [("Triples","catalogue",3,24),("Four","examples4",4,3456)]:
        for row in literal(file,key):
            A=[[count(i,j) for j in row] for i in row]
            require(det(A)==expected,"wrong permutation-count determinant")
            require(all(A[i][j]==A[j][i] for i in range(m) for j in range(m)),"not symmetric")
            longest=max(longest,2*max(row).bit_length()+1)
            cases+=1
    require(cases==146 and longest==19,"direct Gram coverage")
    print(f"Permutation-count DP: {cases} Gram determinants, {count.cache_info().misses} distinct entries, sizes up to {longest}.")


def symbolic_volume(sign,rows,n):
    """A second expansion without paths or permutation summation.

    A term is an integer base vector, with rational coefficient.
    In each gap (d,v), the exponent is d + <v,x>.
    """
    one=(1,)*n
    const=lambda z:{one:Q(z)}
    def add(a,b):
        return {u:a.get(u,0)+b.get(u,0) for u in a.keys()|b.keys()}
    def mul(*args):
        r=const(1)
        for a in args:
            out=Counter()
            for u,x in r.items():
                for v,y in a.items():
                    out[tuple(s*t for s,t in zip(u,v))]+=x*y
            r=out
        return r
    def sub(a,b):
        return add(a,{k:-v for k,v in b.items()})
    def point(row):
        x=y=z=const(0)
        for d,vec in row:
            base=lambda b:{tuple(b**v for v in vec):Q(b)**d}
            x,y,z=(mul(add(mul(const(2),x),const(1)),base(2)),
                   mul(add(mul(const(3),y),x),base(3)),
                   mul(add(mul(const(4),z),y),base(4)))
        return x,y,z
    u,*rest=map(point,rows)
    (a,b,c),(d,e,f),(g,h,i)=[[sub(v,t) for v,t in zip(row,u)] for row in rest]
    det0=add(sub(mul(a,sub(mul(e,i),mul(f,h))),mul(b,sub(mul(d,i),mul(f,g)))),
             mul(c,sub(mul(d,h),mul(e,g))))
    return {k:v for k,v in sub(det0,const(sign)).items() if v}


def check_symbolic(stored,special=None):
    count=0
    for sign,gaps in stored:
        n=sum(a>=H for g in gaps for a in g)
        if not n:
            continue
        positions=iter(range(n))
        def convert(a):
            j=next(positions) if a>=H else -1
            return a-L if a>=H else a, tuple(int(k==j) for k in range(n))
        rows=[[convert(a) for a in g] for g in gaps]
        f,den=polynomial(sign,gaps)
        require({k:Q(v,den) for k,v in f.items()}==symbolic_volume(sign,rows,n),
                "path vs direct determinant expansion")
        count+=1
    if special is not None:
        zero=(0,0,0,0)
        rows=[[(0,(1,0,1,2)),(1,zero)],
              [(0,zero),(1,(0,0,1,2)),(0,zero)],
              [(1,zero),(0,(0,1,1,2)),(0,zero)],
              [(0,(0,0,1,0)),(0,zero),(0,(0,0,0,1))]]
        require(symbolic_volume(-1,rows,4)==special,"residual equation mismatch")
    print(f"Independent symbolic volume: {count} non-isolated boxes matched.")


def check_csv(polys,special):
    import csv
    def rows(name):
        with (ROOT/"evidence"/name).open(encoding="utf-8-sig",newline="") as stream:
            return list(csv.reader(stream))[1:]
    for filename,field,n in [("Triples","catalogue",3),("Four","examples4",4)]:
        data=literal(filename,field)
        cells=rows(f"bases{n}.csv")
        require(len(data)==len(cells),"CSV length")
        for idx,(w,r) in enumerate(zip(data,cells),1):
            expected=[idx,*w,*(word(j) or "epsilon" for j in w),
                      max(j.bit_length() for j in w),
                      " ".join(str(i) for i in sorted(j.bit_count() for j in w)),*check_basis(w)]
            require(r==list(map(str,expected)),"CSV catalogue mismatch")
    cells=rows("remaining.csv")
    require(len(cells)==len(special) and {tuple(map(int,r[1:])):int(r[0]) for r in cells}==special,
            "residual CSV mismatch")
    expected=[]
    for j,(f,den) in enumerate(polys,1):
        s,title=NAMES[j-1]
        top=maxima(f)
        for u,c in sorted(f.items()):
            expected.append(list(map(str,[j,s,title,den,c," ".join(map(str,u)),int(u in top)])))
    require(rows("nine.csv")==expected,"nine shapes CSV mismatch")
    print("Catalogue CSV files and coefficient tables agree with the input and proofs.")


def compare_lean(stored, path):
    # Windows PowerShell 5.1 writes a UTF-16 BOM when redirecting stdout.
    raw=path.read_bytes()
    codec="utf-16" if raw.startswith((b"\xff\xfe",b"\xfe\xff")) else "utf-8-sig"
    lines=raw.decode(codec).splitlines()
    require(lines and lines[-1].strip()=="finiteCheck = true", "Lean census did not finish")
    def triple(x):
        a,(b,c)=x
        return a,b,c
    data=[]
    for row in lines:
        if row.startswith("signed "):
            s,(a,(b,(c,d)))=ast.literal_eval(row[len("signed "):])
            data.append((s,tuple(map(triple,(a,b,c,d)))))
    subset={(s,w) for s,w in stored if all(len(g)==3 for g in w)}
    require(len(data)==len(set(data))==37 and set(data)==subset,"Lean uniform output differs")
    print("Lean run: all 37 signed uniform classes match the four-word sieve.")


def read_lean_rows(path):
    # Check the two lists used in the conditional proof independently of the log.
    s=path.read_text(encoding='utf-8-sig')
    t=[]
    for name,n in (("shortList",21),("longList",16)):
        body=s.split("def "+name+" : List Signed :=",1)[1].split("]",1)[0].strip()+"]"
        grid=ast.literal_eval(body)
        require(len(grid)==n,"wrong list length")
        for sign,*gaps in grid:
            t.append((sign,tuple(gaps)))
    return set(t)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--cpp",action="store_true",help="recompute using C++17")
    a.add_argument("--rust",action="store_true",help="recompute using Rust 2021 with overflow checks")
    a.add_argument("--uniform-only",action="store_true",help="stop before the large-gap certificate")
    a.add_argument("--lean-log",type=Path,default=ROOT/"evidence"/"lean-census.log",help="file from CheckCensus.lean")
    args = a.parse_args()
    triples()
    data = parse((ROOT/"evidence"/"reduced.txt").read_text(encoding="utf-8-sig"))
    if args.cpp:
        rebuild(data,False)
    if args.rust:
        rebuild(data,True)
    if not (args.cpp or args.rust):
        print("Using stored sieve output. Add --cpp or --rust for a fresh census.")
    compare_lean(data,args.lean_log)
    require(read_lean_rows(ROOT/"lean"/"WordBases"/"Certificate.lean")==
            {(s,w) for s,w in data if all(len(g)==3 for g in w)},"Lean source records differ")
    uniform_cases(data)
    direct_gram()
    check_products()
    if args.uniform_only:
        print('All requested equal-weight checks passed.')
        return
    polys = classify(data)
    analytic_inputs(polys)
    shape9_test(*polys[8])
    res=residual(*polys[5])
    check_symbolic(data,res)
    check_csv(polys,res)
    period=lift_all(polys)
    spacing(period,polys,res)
    towers()
    print("All requested finite checks passed. No unconditional 130 upper bound is assumed.")


if __name__ == "__main__":
    main()
