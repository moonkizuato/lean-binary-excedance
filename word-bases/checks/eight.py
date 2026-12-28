"""Height eight, including every batch from two independent searches.

The default mode parses the raw output, compares the two reductions, redoes
stage one and all final tests with exact Python integers and checks the Lean
list. To reconstruct the entire finite cover use --both. For long runs,
--resume DIR saves per-batch output under a new or matching build key.
"""
import argparse
import ast
import csv
import hashlib
import io
import itertools
import math
import os
import subprocess
import tempfile
from pathlib import Path
from seven import (EVIDENCE, LEAN, STAGES, SCREEN, LAST, HEADER, SHAPES, MASK,
                   as_lean, clip, columns, det, fingerprint, first, primitive, require)

HEIGHT = 8
EXTRA = 2161
JOINT = LAST * EXTRA
PLAN = STAGES + ((2160, 5, EXTRA),)
LANGS = ("cpp", "rust")
CAPTURE = "eight-batches.txt"


def periods(plan=PLAN):
    old_p, old_c = 1, 0
    for p, c, q in plan:
        require(p % old_p == 0 and c >= old_c and q > 1, "stage order")
        for k in range(HEIGHT+2):
            require(pow(k, p+c, q) == pow(k, c, q), f"period for {k} modulo {q}")
        # Each lift must have exactly one parent, even when the cutoff changes.
        children = []
        for r in range(old_p+old_c):
            for g in ([r] if r < old_c else range(r, p+c, old_p)):
                require(clip(g,old_p,old_c) == r, "bad parent")
                children.append(g)
        require(sorted(children)==list(range(p+c)), "lift partition")
        old_p, old_c = p,c
    require(plan == PLAN and math.gcd(LAST, EXTRA)==1, "unexpected plan")
    require(all(pow(k,2165,q)==pow(k,5,q)
                for k in range(10) for q in (SCREEN,JOINT)), "joint periods")
    grid = (LEAN/"DescentGrid.lean").read_text(encoding="utf-8-sig")
    require("∀ k : Fin 10" in grid and f"periods {JOINT} :=" in grid
            and f"def screen : ℕ := {SCREEN}\n" in grid, "Lean period constants")


def unpack(lines, part, num):
    """Parse one complete stdout, including both shapes and all stage keys."""
    require(0 <= part < num <= 65536, "batch bounds")
    rows = list(csv.reader(lines))
    require(rows and rows.pop(0) == HEADER.split(","), "wrong header")
    stats, pools, finalists, survivors = {}, {}, {}, {}
    for s in SHAPES:
        if num > 1:
            require(rows and len(rows[0])==5 and
                    rows[0][:4]==["shard",s,str(part),str(num)], "wrong shard")
            pools[s] = int(rows.pop(0)[4])
            require(pools[s]>=0, "negative pool")
        for i,(p,c,q) in enumerate(STAGES,1):
            require(rows and len(rows[0])==8 and
                    rows[0][:5]==list(map(str,(s,i,p,c,q))), "wrong shape, step or modulus")
            v,n,sm = map(int,rows.pop(0)[5:])
            require(0<=n<=v<=MASK and 0<=sm<=MASK, "out-of-range count")
            stats[s,i] = v,n,sm
        if num == 1:
            pools[s] = stats[s,3][1]
        for tag,step,groups in [("class",10,finalists),("unresolved",11,survivors)]:
            triples = groups[s] = []
            while rows and rows[0][:2]==[tag,s]:
                items = list(map(int,rows.pop(0)[2:]))
                require(len(items)==3*HEIGHT, "truncated triple")
                triples.append(tuple(tuple(items[i:i+HEIGHT]) for i in range(0,24,8)))
            require(triples == sorted(set(triples)), "duplicate or unsorted batch")
            require(stats[s,step][1:]==(len(triples),sum(map(fingerprint,triples))&MASK),
                    "batch list or checksum")
    require(not rows,"unexpected batch trailer")
    return stats,pools,finalists,survivors


def combine(batches):
    """Stages 1 to 3 precede the split. Only subsequent stages are additive."""
    num = len(batches)
    require(1<=num<=65536, "bad number of batches")
    counts = {}
    pools = dict.fromkeys(SHAPES,0)
    finalists = {s:[] for s in SHAPES}
    survivors = {s:[] for s in SHAPES}
    for part,lines in enumerate(batches):
        stats,sizes,classes,tail = unpack(lines,part,num)
        for s in SHAPES:
            pools[s] += sizes[s]
            finalists[s].extend(classes[s])
            survivors[s].extend(tail[s])
        for key,(v,n,sm) in stats.items():
            if key[1]<=3:
                require(counts.setdefault(key,(v,n,sm))==(v,n,sm),"different prefix")
            else:
                u,m,ck = counts.get(key,(0,0,0))
                require(u+v<=MASK and m+n<=MASK, "total overflow")
                counts[key] = u+v,m+n,(ck+sm)&MASK
    for s in SHAPES:
        require(pools[s]==counts[s,3][1], "incomplete step-three partition")
        finalists[s].sort()
        survivors[s].sort()
        require(len(set(finalists[s]))==len(finalists[s]), "duplicate between shards")
    return counts,finalists,survivors


def read_batches(text, num=128):
    # Framing is explicit, so empty batches, omissions and duplicated keys fail.
    lines = text.splitlines()
    pos = 0
    data = {}
    for lang in LANGS:
        records = []
        for i in range(num):
            marker = f"=== {lang} {i} {num} ==="
            require(pos<len(lines) and lines[pos]==marker, "capture out of order")
            pos += 1
            start = pos
            while pos<len(lines) and not lines[pos].startswith("==="):
                pos += 1
            records.append(lines[start:pos])
        data[lang] = combine(records)
    require(pos == len(lines), "unexpected capture trailer")
    require(data["cpp"]==data["rust"], "two exhaustive searches differ")
    return data["cpp"]


def crosscheck(counts, groups, survivors, redo_first=True):
    """Return the 12-stage ledger and independent exact determinant residues."""
    periods()
    complete = counts.copy()
    output = []
    for s in SHAPES:
        low = s=="mixed"
        if redo_first:
            require(first(8,low)==counts[s,1], "first-step mismatch")
        rows = groups[s]
        require(rows==sorted(set(rows)), "duplicate candidate")
        require((len(rows),sum(map(fingerprint,rows))&MASK)==counts[s,10][1:],
                "stage-ten mismatch")
        tail = []
        for t in rows:
            x,y,z = t
            require(all(len(a)==8 and all(0<=g<2164 and g!=4 for g in a) for a in t),
                    "cutoff change would need another lift")
            require(not low or x[0]==0, "invalid padding")
            require(x[-1] or (low and (y[-1] or z[-1])), "bad final bit")
            require(primitive(x,low) and primitive(y,False) and primitive(z,False),
                    "nonprimitive row")
            d = det(columns(x,low),columns(y),columns(z))
            require(d%SCREEN==1, "failed earlier tests")
            if d%LAST==1:
                tail.append(t)
            require(d%JOINT!=1, "terminal tests did not exclude a candidate")
            output.append((s,t,d%LAST,d%EXTRA))
        require(tail==survivors[s], "step eleven differs from exact arithmetic")
        require(counts[s,11]==(len(rows),len(tail),sum(map(fingerprint,tail))&MASK),
                "wrong penultimate tally")
        complete[s,12] = len(tail),0,0
    return complete,output

def csv_text(rows):
    out = io.StringIO()
    csv.writer(out,lineterminator="\n").writerows(rows)
    return out.getvalue()


def tables(complete, output):
    stages = [HEADER.split(",")]
    for s in SHAPES:
        for i,step in enumerate(PLAN,1):
            stages.append((s,i,*step,*complete[s,i]))
    classes = [("shape","x","y","z","det_mod_2592","det_mod_2161")]
    for s,t,d,e in output:
        classes.append((s,*(" ".join(map(str,r)) for r in t),d,e))
    return {"eight-stages.csv":csv_text(stages),"eight-classes.csv":csv_text(classes)}


def lean_rows():
    source = (LEAN/"OuterList.lean").read_text(encoding="utf-8-sig")
    table = source.split("def finals8 : List Entry :=",1)[1].split("def Cover8",1)[0]
    require(f"test {JOINT} " in source, "wrong Lean modulus")
    return ast.literal_eval(table.strip())


def validate(archive, redo_first=True):
    raw = read_batches(archive)
    complete,output = crosscheck(*raw,redo_first=redo_first)
    for name,value in tables(complete,output).items():
        require((EVIDENCE/name).read_text(encoding="utf-8-sig")==value,"different "+name)
    require(lean_rows()==[as_lean(t,s=="mixed") for s,t,_,_ in output],"Lean list mismatch")
    return raw


def rerun(lang, args, reference):
    with tempfile.TemporaryDirectory(prefix="height8-") as td:
        exe = Path(td)/("cover.exe" if os.name=="nt" else "cover")
        if lang=="cpp":
            cmd = [os.environ.get("CXX","g++"),"-std=c++17","-O3","-Wall",
                   "-Wextra","-pedantic","-pthread","-DHEIGHT=8"]
            src = Path(__file__).with_suffix(".cpp").resolve()
            if args.native:
                cmd.append("-march=native")
        else:
            cmd = [os.environ.get("RUSTC","rustc"),"--edition=2021","-O"]
            src = Path(__file__).with_suffix(".rs").resolve()
            if args.native:
                cmd.extend(["-C","target-cpu=native"])
        subprocess.run(cmd+[str(src),"-o",str(exe)],cwd=td,check=True)
        directory = Path(td)
        if args.resume:
            key = hashlib.sha256(src.read_bytes()+repr(cmd).encode()).hexdigest()
            directory = args.resume/f"{lang}-{key}-{args.parts}"
            directory.mkdir(parents=True,exist_ok=True)
        batches = []
        for i in range(args.parts):
            path = directory/f"batch-{i:05}.csv"
            if path.exists():
                lines = path.read_text(encoding="ascii").splitlines()
                unpack(lines,i,args.parts)
                tag = "cached"
            else:
                cmdline = list(map(str,(exe,args.threads,i,args.parts)))
                run = subprocess.run(cmdline,cwd=td,check=True,stdout=subprocess.PIPE,text=True)
                lines = run.stdout.splitlines()
                unpack(lines,i,args.parts)
                tmp = path.with_suffix(".partial")
                tmp.write_text(run.stdout,encoding="ascii")
                tmp.replace(path)
                tag = "recomputed"
            batches.append(lines)
            print(f"{lang} batch {i+1}/{args.parts} {tag}",flush=True)
        require(combine(batches)==reference,f"{lang} replay differs from evidence")
        print(f"{lang} all stages and both lists agree",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both",action="store_true",help="rerun both exhaustive searches")
    parser.add_argument("--cpp",action="store_true",help="recompute with C++17")
    parser.add_argument("--rust",action="store_true",help="recompute with Rust 2021")
    parser.add_argument("--native",action="store_true",help="tune builds for this CPU")
    parser.add_argument("--threads",type=int,choices=range(1,17),default=1)
    parser.add_argument("--parts",type=int,default=128,help="1 to 65536 disjoint batches")
    parser.add_argument("--resume",type=Path,help="use a private working directory for batch files")
    args = parser.parse_args()
    require(1<=args.parts<=65536, "parts must be between 1 and 65536")
    raw = validate((EVIDENCE/CAPTURE).read_text(encoding="ascii"))
    print("OK: 128 C++ and 128 Rust batches, same totals and sorted lists")
    for s in SHAPES:
        print(f"height 8 {s}: {len(raw[1][s])} after step 10, "
              f"{len(raw[2][s])} after step 11, zero after step 12")
    print(f"OK: first stage, all periods, Lean literals and exact residues modulo {JOINT}",
          flush=True)
    for lang in LANGS:
        if args.both or getattr(args,lang):
            rerun(lang,args,raw)
    if not (args.cpp or args.rust or args.both):
        print("Intermediate stages read from archived outputs. Use --both for a fresh replay.")


if __name__=="__main__":
    main()
