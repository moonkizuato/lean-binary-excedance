"""Short profiles, constructive witnesses and counts by length.

Uses only Python's standard library. Signed determinants are in increasing
decimal-code order. No test here assumes global completeness of a catalogue.
"""
import argparse
import csv
import io
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

sys.dont_write_bytecode = True
from directions import all_profiles
from profiles import cuts, words, weight_vector
from verify import ROOT, blocks, check_basis, det, require

EVIDENCE = ROOT / "evidence"
LIST_HEADER = ("arity", "rank", "codes", "weight_profile", "max_length", "det_T", "det_B")
COUNT_HEADER = ("arity", "short_profiles", "witnesses", "max_length_bound",
                "scaled_error", "energy")
LENGTH_HEADER = ("arity", "max_bits", "represented_profiles", "witnesses", "new_at_length")


def read(name):
    with (EVIDENCE / name).open(encoding="utf-8-sig", newline="") as fh:
        return list(csv.DictReader(fh))


def table(header, rows):
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(header)
    out.writerows(rows)
    return buf.getvalue()


def short(b):
    return all(end - start < (4 if start == 0 else 3) for start, end in cuts(b))


def initial(m):
    rows = [tuple(sorted(int(r[f"code{i+1}"]) for i in range(m)))
            for r in read(f"bases{m}.csv")]
    require(len(rows) == len(set(rows)) == {3: 16, 4: 130}[m], "initial count")
    for w in rows:
        check_basis(w)
    return rows


def append_ones(w, j):
    return tuple(((x+1) << j) - 1 for x in w)


@lru_cache(None)
def tails(j):
    """Ordered list for a prefix of j rows. Each variable-size tail is sorted."""
    require(j >= 2, "offset")
    eq = [w for w in initial(3) if weight_vector(w) == (2,2,2)]
    low = [w for w in initial(3) if weight_vector(w) == (1,2,2)]
    high = [append_ones(w, j) for w in eq + low]
    extra = [append_ones((7,9,x), j-1) for x in (22,38)]
    triples = high + extra
    require(len(set(triples)) == 15 and len(eq) == 7 and len(low) == 6, "tail sizes")
    require(Counter(map(weight_vector, triples)) ==
            {(j+2,)*3: 7, (j+1,j+2,j+2): 8}, "tail profiles")
    single = ((1 << j)-1,)
    pair = ((2 << j)-1, (3 << j)-1)
    for w in [single, pair, *triples]:
        n = j + len(w)
        require(min(weight_vector(w)) >= j and max(weight_vector(w)) < n, "weight separation")
        require(max(w).bit_length() <= n+5, "tail length")
        require(abs(det([blocks(x, n)[j:] for x in w])) == 1, "diagonal minor")
    return [[single], [pair], triples]


def family(m, small):
    """Enumerate first by last-piece length, then prefix rank, then tail rank."""
    if m <= 4:
        return small[m]
    out = []
    for k in (1,2,3):
        j = m-k
        for u in small[j]:
            for v in tails(j)[k-1]:
                out.append(tuple(sorted(u+v)))
    return out


def counts():
    d = [1,1,2,5,14]
    c = [1,1,2,16,130]
    for n in range(5,22):
        d.append(d[-1]+d[-2]+2*d[-3])
        c.append(c[-1]+c[-2]+15*c[-3])
    r = [45*v - 43*3**m for m,v in enumerate(c)]
    result = []
    for m, row in enumerate(read("packing.csv"), 1):
        if m < 2:
            continue
        require(int(row["arity"]) == m and int(row["finite_bound"]) == d[m]
                == 3*2**(m-2)-1+3*(m%3==1), "profile recurrence")
        e = (r[m+1]+r[m])**2 + 4*r[m]**2
        require(e == 897480*5**(m-2), "error identity")
        if m >= 4:
            require(r[m]+2*r[m-1]+5*r[m-2] == 0, "residual recurrence")
        tails(m)
        result.append((m, d[m], c[m], m+5, r[m], e))
    require(len(result) == 19, "missing count rows")
    return d, c, result


def local_counts(b, L, small):
    """Second count, per profile, from the rightmost cut. Do not enumerate products."""
    if len(b) <= 4:
        return sum(weight_vector(w)==b and max(w).bit_length()<=L for w in small[len(b)])
    j, end = list(cuts(b))[-1]
    choices = tails(j)[end-j]
    factor = sum(weight_vector(w)==b[j:] and max(w).bit_length()<=L for w in choices)
    return local_counts(b[:j], L, small) * factor


def audit(m, rows, d, c, small):
    require(len(rows) == len(set(rows)) == c[m], "witness count or duplicate")
    shapes = {p for p in all_profiles(m) if short(p)}
    require(len(shapes)==d[m], "shape count")
    grouped = defaultdict(Counter)
    listing = []
    for i,w in enumerate(rows, 1):
        require(w == tuple(sorted(w)), "word order")
        a,b = check_basis(w)
        profile, length = weight_vector(w), max(w).bit_length()
        require(profile in shapes and length <= m+5, "profile or length")
        grouped[profile][length] += 1
        if m >= 5:
            listing.append((m, i, words(w), words(profile), length, a, b))
    require(grouped.keys() == shapes, "unrepresented profile")
    lengths, total = [], 0
    for L in range(m+6):
        seen, cumul = 0, 0
        for p,z in grouped.items():
            by_list = sum(z[t] for t in range(L+1))
            require(by_list==local_counts(p,L,small), "profile product")
            seen += int(by_list>0)
            cumul += by_list
        lengths.append((m,L,seen,cumul,cumul-total))
        total = cumul
    require(total == c[m], "cumulative total")
    if m == 6:
        exact = read("exact-six.csv")
        keys = {tuple(map(int,r["weights"].split())) for r in exact}
        given = {tuple(sorted(map(int,r["codes"].split()))) for r in exact}
        require(len(keys)==4 and len(given)==195 and
                given=={w for w in rows if weight_vector(w) in keys}, "six-row slice")
    return listing, lengths


def results():
    d,c,numbers = counts()
    require(c[5:10] == [176,546,2672,5858,16720], "small values")
    small = {2:[(0,1),(1,2)], 3:initial(3), 4:initial(4)}
    listing, histogram = [], []
    for m in range(2,10):
        small[m] = family(m, small)
        rows, bins = audit(m,small[m],d,c,small)
        listing.extend(rows)
        histogram.extend(bins)
        print(f"{m} rows, {d[m]} profiles, {c[m]} sets, cumulative: " +
              " ".join(str(z[3]) for z in bins if z[1]>=m-1))
    require(len(listing)==25972, "full lists")
    return {"short-lists.csv":table(LIST_HEADER,listing),
            "short-counts.csv":table(COUNT_HEADER,numbers),
            "short-lengths.csv":table(LENGTH_HEADER,histogram)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write tables into a new directory")
    args = parser.parse_args()
    tables = results()
    if args.write:
        args.write.mkdir()
    for name, s in tables.items():
        if args.write:
            with (args.write/name).open("x",encoding="utf-8",newline="") as out:
                out.write(s)
        else:
            require((EVIDENCE/name).read_text(encoding="utf-8-sig")==s, "table differs: "+name)
    print("OK: 25,972 sets at arities 5-9. All 195 earlier six-row sets agree.")
    print("Local minors checked at offsets 2-20. Completeness is a separate argument.")


if __name__ == "__main__":
    main()
