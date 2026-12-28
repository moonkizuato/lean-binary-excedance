"""Certificate cross-check for one-bit descent at heights 6 and 7.

Default: validate the stated periods, first and last steps, Lean literals
and the format of the stage ledgers. --both recomputes every stage in two
coordinate systems. Neither executable takes a list of candidates as input.
"""
import argparse
import ast
import csv
import itertools
import math
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "evidence"
LEAN = ROOT / "lean" / "WordBases"
STAGES = (
    (1, 1, 2), (2, 1, 6), (4, 1, 30), (4, 4, 48), (12, 4, 819),
    (60, 4, 520025), (180, 4, 3435561), (360, 4, 2993),
    (720, 4, 4097), (2160, 4, 6919599367), (2160, 5, 2592),
)
SCREEN = math.lcm(*(s[2] for s in STAGES[:-1]))
LAST = STAGES[-1][2]
HEADER = "shape,step,period,cutoff,modulus,visited,retained,checksum"
SHAPES = ("mixed", "equal")
SIZES = {(6, "mixed"): 1, (6, "equal"): 0, (7, "mixed"): 4, (7, "equal"): 14}
MASK = 2**64-1


def require(ok, message):
    if not ok:
        raise ValueError(message)


def clip(a, p, c):
    return a if a < c else c+(a-c) % p


def periods(stages=STAGES):
    prev, cut = 1, 0
    for p, c, q in stages:
        require(p % prev == 0 and c >= cut and q > 1, "stage order")
        for k in range(9):
            require(pow(k, p+c, q) == pow(k, c, q), "invalid period")
        # Every new representative has exactly one parent.
        descendants = []
        for r in range(prev+cut):
            children = [r] if r < cut else range(r, p+c, prev)
            for t in children:
                require(clip(t, prev, cut) == r, "wrong parent")
                descendants.append(t)
        require(sorted(descendants) == list(range(p+c)), "incomplete partition")
        prev, cut = p, c
    grid = (LEAN/"DescentGrid.lean").read_text(encoding="utf-8-sig")
    require(f"def screen : ℕ := {SCREEN}\n" in grid, "wrong Lean screen")
    require((prev, cut, stages[-1][2]) == (2160, 5, LAST), "last period")


def primitive(row, low):
    """Exact first-zero test. A row with no zero needs no restriction."""
    for k, e in enumerate(row, 1):
        if e:
            value = ((0, k, math.comb(k, 2)) if low else
                     (k+1, math.comb(k+1, 2), math.comb(k+1, 3)))
            d = math.gcd(*value)
            require((d == 1) == ((2 % k if low else 6 % (k+1)) == 0), "first zero")
            require(d == 1 or math.gcd(SCREEN, d) > 1, "nonunit not excluded")
            return d == 1
    return True


def columns(row, low=False):
    """Exact B values, without reduction. Skip the dummy in a lighter row."""
    a, b, c = 1, 0, 0
    for k, e in enumerate(row[int(low):], 1):
        a, b, c = a*(k+1)**e, (b+k*a)*k**e, (c+(k-1)*b)*(k-1)**e
    return (0, a, b) if low else (a, b, c)


def det(x, y, z):
    (a,b,c), (d,e,f), (g,h,i) = x, y, z
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def fingerprint(t):
    z = 1
    for a in itertools.chain.from_iterable(t):
        z = (4099*z+a+1) & MASK
    return z


def first(h, mix):
    """Brute force over every zero/nonzero pattern with primitive first zero."""
    def rows(low):
        for g in itertools.product((0,1), repeat=h):
            if low and g[0]:
                continue
            if primitive(g, low):
                yield g, columns(g, low)
    tall = list(rows(False))
    short = list(rows(True)) if mix else tall
    count = total = 0
    for (x,u),(y,v),(z,w) in itertools.product(short, tall, tall):
        if not (x[-1] or (mix and (y[-1] or z[-1]))):
            continue
        if det(u,v,w) % 2 == 1:
            count += 1
            total = (total+fingerprint((x,y,z))) & MASK
    return len(short)*len(tall)**2, count, total


def as_lean(t, mix):
    x, y, z = t
    return (list(reversed(x[int(mix):])), list(reversed(y)), list(reversed(z)))


def finals_lean():
    source = (LEAN/"DescentList.lean").read_text(encoding="utf-8-sig")
    table = source.split("def finals : List Entry :=", 1)[1].split("def front", 1)[0]
    return ast.literal_eval(table.strip())


def check_end(h, shape, rows, penultimate):
    mix = shape == "mixed"
    require(len(rows) == SIZES[h, shape] == penultimate[1], "missing class")
    require(rows == sorted(rows) and len(set(rows)) == len(rows), "duplicate or unsorted")
    require(sum(map(fingerprint, rows)) & MASK == penultimate[2], "checksum mismatch")
    residues = []
    for t in rows:
        x, y, z = t
        require(all(len(a)==h and all(0<=v<2164 and v!=4 for v in a)
                    for a in t), "cutoff change would need another lift")
        require(not mix or x[0]==0, "bad padding")
        require(x[-1] or (mix and (y[-1] or z[-1])), "not a counterexample pattern")
        require(primitive(x,mix) and primitive(y,False) and primitive(z,False), "first row")
        d = det(columns(x,mix), columns(y), columns(z))
        require(d % SCREEN == 1, "failed first ten moduli")
        require(d % LAST != 1, "last test failed to exclude a survivor")
        residues.append(d % LAST)
    return residues


def read_tables():
    with (EVIDENCE/"seven-stages.csv").open(encoding="utf-8-sig", newline="") as f:
        data = list(csv.reader(f))
    require(data.pop(0) == ("height,"+HEADER).split(","), "stage header")
    order = [(h, s, i) for h in (6,7) for s in SHAPES for i in range(1,12)]
    require([(int(r[0]),r[1],int(r[2])) for r in data] == order, "stage keys")
    counts = {}
    for (h,s,i),r in zip(order,data):
        p,c,q,n,k,sm = map(int, r[3:])
        require((p,c,q) == STAGES[i-1], "wrong parameters")
        require(0 <= k <= n < 2**64 and 0 <= sm <= MASK, "count overflow")
        counts[h,s,i] = n,k,sm
    groups = {key:[] for key in SIZES}
    residues = {key:[] for key in SIZES}
    with (EVIDENCE/"seven-classes.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = csv.reader(f)
        require(next(rows)==["height","shape","x","y","z","det_mod_2592"], "class header")
        for h,s,x,y,z,d in rows:
            key = (int(h),s)
            groups[key].append(tuple(tuple(map(int,a.split())) for a in (x,y,z)))
            residues[key].append(int(d))
    return counts, groups, residues


def validate(counts, groups, residues, lean, full_first=True):
    periods()
    expected = []
    for h in (7,6):
        for shape in SHAPES:
            key = h,shape
            if full_first:
                require(first(h,shape=="mixed") == counts[h,shape,1], "step one")
            require(check_end(h,shape,groups[key],counts[h,shape,10]) == residues[key],
                    "wrong final residue")
            require(counts[h,shape,11] == (len(groups[key]),0,0), "last step")
            expected.extend(as_lean(t,shape=="mixed") for t in groups[key])
    require(lean == expected, "Lean list differs")
    return expected

def expected_output(h, counts, groups):
    lines = [HEADER]
    for s in SHAPES:
        for i, stage in enumerate(STAGES, 1):
            lines.append(",".join(map(str, (s,i,*stage,*counts[h,s,i]))))
        for t in groups[h,s]:
            lines.append("class,"+s+","+",".join(map(str,itertools.chain.from_iterable(t))))
    return lines


def run(h, lang, args, expected):
    with tempfile.TemporaryDirectory(prefix="descent-") as td:
        exe = Path(td)/("check.exe" if os.name=="nt" else "check")
        if lang == "cpp":
            cmd = [os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-Wall",
                   "-Wextra", "-pedantic", "-pthread", f"-DHEIGHT={h}"]
            if args.native:
                cmd.append("-march=native")
            src = Path(__file__).with_suffix(".cpp")
        else:
            cmd = [os.environ.get("RUSTC", "rustc"), "--edition=2021", "-O"]
            if h==6:
                cmd.extend(["--cfg","h6"])
            if args.native:
                cmd.extend(["-C","target-cpu=native"])
            src = Path(__file__).with_suffix(".rs")
        subprocess.run(cmd+[str(src), "-o", str(exe)], cwd=td, check=True)
        out = subprocess.run([str(exe), str(args.threads)], cwd=td, check=True,
                             stdout=subprocess.PIPE, text=True).stdout
        require(out.splitlines()==expected, f"{lang} height {h} differs from the tables")
        print(f"height {h}, {lang}: every stage, checksum and final class agrees", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--both", action="store_true", help="recompute in C++17 and Rust 2021")
    p.add_argument("--cpp", action="store_true", help="recompute in C++17")
    p.add_argument("--rust", action="store_true", help="recompute in Rust 2021")
    p.add_argument("--native", action="store_true", help="tune temporary programs for this CPU")
    p.add_argument("--threads", type=int, default=1, choices=range(1,17))
    args = p.parse_args()
    counts, groups, residues = read_tables()
    expected = validate(counts, groups, residues, finals_lean())
    print(f"OK: {len(counts)} stage records, screen {SCREEN}, all periods and first steps")
    print(f"OK: {len(expected)} Lean entries, exact final residues, no survivor", flush=True)
    for h in (6,7):
        for lang in ("cpp", "rust"):
            if args.both or getattr(args,lang):
                run(h, lang, args, expected_output(h, counts, groups))
    if not (args.cpp or args.rust or args.both):
        print("Intermediate stages were not rerun. Use --both for a full replay.")


if __name__ == "__main__":
    main()
