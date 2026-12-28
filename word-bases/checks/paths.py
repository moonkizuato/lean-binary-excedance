"""Independent finite checks for the two adjacent layers (Python 3.10+).

Compute every determinant directly in the B coordinates. Separately
generate increasing partial contractions and pass through both maps.
The default compares the saved records without modifying them.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import csv
import io
import json
from verify import det, require

DATA = Path(__file__).resolve().parents[1] / 'evidence'


@lru_cache(None)
def row(n, m, h, x):
    """Build the bit string, including the empty word, then apply the B update."""
    require(m >= 0 and 0 <= h < n and 1 <= x <= m+h+1, 'label outside the level')
    bits = '1'*(m+h) if x == 1 else '1'*(x-1)+'0'+'1'*(m+h+1-x)
    require(bits.count('1') == m+h and bits.count('0') <= 1, 'word size')
    b = [1] + [0]*(m+n-1)
    for bit in bits:
        for j in range(len(b)-1, 0, -1):
            b[j] = (j+1)*b[j] + int(bit)*b[j-1]
    return b[m:]


def absolute(n, m, light, heavy):
    require(n == len(light)+len(heavy), 'wrong number of rows')
    return abs(det([row(n, m, n-2, x) for x in light] +
                   [row(n, m, n-1, x) for x in heavy]))


def unpack(n, light, heavy):
    """Return magnitude, index and alternating chain, or None for singular."""
    require(n >= 1 and len(heavy) > 0 and n == len(heavy)+len(light), 'profile size')
    for line,cap in [(light,n-1),(heavy,n)]:
        require(all(1 <= v <= cap for v in line) and
                all(x<y for x,y in zip(line,line[1:])), 'initial nodes')
    cuts = sorted(set(range(1, n)).difference(light))
    gaps = tuple(zip((0,)+heavy, heavy))
    hits = [sum(lo <= t < hi for t in cuts) for lo, hi in gaps]
    if hits.count(0) != 1:
        return None
    r = hits.index(0)
    require(all(v == int(i != r) for i, v in enumerate(hits)), 'gap counts')
    a = gaps[r][1]-gaps[r][0]
    x = tuple(t - a*(i >= r) for i, t in enumerate(cuts))
    b = tuple(t - a*(i > r) for i, t in enumerate(heavy) if i != r)
    require(len(x) == len(b) and
            all((b[i-1] if i else int(r > 0)) <= t < b[i] <= n-a
                for i, t in enumerate(x)), 'interleaving')
    return a, r, x, b


def pack(n, a, r, x, b):
    require(1 <= a <= n and 0 <= r <= len(b) and len(x) == len(b), 'bad indices')
    require(all((b[i-1] if i else int(r > 0)) <= t < b[i] <= n-a
                for i,t in enumerate(x)), 'bad chain')
    heavy = [v+a*(i >= r) for i, v in enumerate(b)]
    heavy.insert(r, a+(b[r-1] if r else 0))
    cuts = {v+a*(i >= r) for i, v in enumerate(x)}
    light = tuple(sorted(set(range(1, n)).difference(cuts)))
    return light, tuple(heavy)


def from_chain(r, x, b):
    """Direct formula in terms of interval widths."""
    if not b:
        return (), ()
    w = [v-u for u,v in zip(x,b)]
    d = tuple(v - (x[0] if i < r else 0) for i,v in enumerate(b))
    shift = b[r-1]-sum(w[:r]) if r else 0
    e = tuple(shift+sum(w[:i+1]) for i in range(len(w)))
    return d, e


def to_chain(d, e):
    require(contraction(max(d+e, default=0),d,e), 'not a contraction')
    if not d:
        return 0, (), ()
    r = sum(u < v for u,v in zip(d,e))
    c = e[r-1]-d[r-1] if r else 0
    ends = tuple(u+c*(i < r) for i,u in enumerate(d))
    widths = [min(d[0],e[0])] + [v-u for u,v in zip(e,e[1:])]
    return r, tuple(b-w for b,w in zip(ends,widths)), ends


def contraction(M, d, e):
    return (len(d) == len(e) and all(1 <= x <= M for x in d+e)
            and all(0 < e[i]-e[i-1] <= d[i]-d[i-1] for i in range(1,len(d))))


def choose(n, k):
    return comb(n,k) if n >= k >= 0 else 0


def expected(M, k):
    return choose(M+k,2*k) + k*choose(M+k-1,2*k)


def maps_check(limit):
    pairs = count = 0
    for M in range(limit+1):
        for k in range(M+1):
            labels = list(combinations(range(1,M+1),k))
            tally = Counter()
            for d in labels:
                for e in labels:
                    pairs += 1
                    if not contraction(M,d,e):
                        continue
                    r,x,b = to_chain(d,e)
                    require(from_chain(r,x,b) == (d,e), 'map round trip')
                    for a in (1,2,5):
                        light,heavy = pack(M+a,a,r,x,b)
                        require(unpack(M+a,light,heavy) == (a,r,x,b), 'gap round trip')
                    tally[r] += 1
                    count += 1
            for r in range(k+1):
                require(tally[r] == choose(M+k-int(r>0),2*k), 'rightward count')
            require(sum(tally.values()) == expected(M,k), 'rank count')
    return dict(max_chain=M, pairs=pairs, contractions=count)


def edge_check(limit, max_offset):
    checks = hits = 0
    for n in range(2,limit+1):
        for h in range(n-1):
            d = n-1-h
            possible = {(v,v+d) for v in range(1,h+2)}
            possible.update((v,j) for v in range(d+1,h+2) for j in (d,v))
            require(len(possible) == h+1+2*max(0,2*h+2-n), 'one-light formula')
            for m in range(max_offset+1):
                accepted = set()
                for heavy in combinations(range(1,n+m+1),n-1):
                    R = [row(n,m,n-1,j) for j in heavy]
                    for v in range(1,m+h+2):
                        checks += 1
                        value = abs(det([row(n,m,h,v)]+R))
                        if heavy[-1] <= n:
                            u, = set(range(1,n+1)).difference(heavy)
                            if v <= h+1:
                                residual = (-1)**v*choose(d,u-v)-choose(d,u)
                                require(value == abs(residual), 'one-light determinant')
                            else:
                                require(value >= 2, 'outside light node')
                        if value == 1:
                            require(heavy[-1] <= n and v <= h+1, 'extra node')
                            accepted.add((v,u))
                            hits += 1
                require(accepted == possible, 'wrong one-light list')
    return dict(max_width=limit,max_offset=max_offset,tests=checks,units=hits)


def offset_example():
    cases = []
    for m in (0,1):
        cases.append({(e,y) for e in combinations(range(1,6+m),3)
                      for y in combinations(range(1,7+m),3)
                      if absolute(6,m,e,y) == 1})
    new = cases[1]-cases[0]
    require(cases[0] < cases[1] and len(cases[0]) == 65 and
            new == {((1,4,6),(3,5,6))}, 'offset witness')
    return dict(width=6, light_count=3, offsets=[0,1], counts=list(map(len,cases)),
                new_nodes=sorted(new))


def path_check(limit):
    counts = []
    records = []
    tests = matches = 0
    for n in range(1,limit+1):
        nonzero = units = total = 0
        for k in range(n):
            q = n-k-1
            seen = Counter()
            for light in combinations(range(1,n),q):
                for heavy in combinations(range(1,n+1),k+1):
                    total += 1
                    a = absolute(n,0,light,heavy)
                    gap = unpack(n,light,heavy)
                    require(a == (gap[0] if gap else 0), 'B versus gap')
                    if a == 0:
                        seen[0,-1] += 1
                        continue
                    nonzero += 1
                    units += int(a == 1)
                    _,r,x,b = gap
                    require(pack(n,*gap) == (light,heavy), 'word round trip')
                    d,e = from_chain(r,x,b)
                    require(r == sum(i<j for i,j in zip(d,e)), 'marked index')
                    require(contraction(n-a,d,e), 'contraction condition')
                    require(to_chain(d,e) == (r,x,b), 'inverse contraction')
                    seen[a,r] += 1
            size = comb(n-1,k)*comb(n,k+1)
            require(sum(seen.values()) == size, 'pool size')
            whole = 0
            for a in range(q+1,0,-1):
                rank_count = 0
                for r in range(k+1):
                    amount = choose(n-a+k-int(r>0),2*k)
                    require(seen[a,r] == amount, 'marked binomial coefficient')
                    records.append((n,q,k+1,a,r,amount))
                    rank_count += amount
                require(rank_count == expected(n-a,k), 'total per magnitude')
                whole += rank_count
                z = q+2-a
                require(whole == choose(z+2*k,2*k+1)+k*choose(z+2*k-1,2*k+1),
                        'tail sum')
            require(seen[0,-1]+whole == size, 'singular count')
            records.append((n,q,k+1,0,'',size-whole))
        require(total == comb(2*n-1,n), 'all candidate sets')
        counts.append(units)
        if n >= 5:
            require(units+11*counts[-3]+counts[-5] == 6*(counts[-2]+counts[-4]),
                    'univariate recurrence')
        require(nonzero == sum(counts), 'positive shifted levels')
        tests += total
        matches += nonzero
    return records,dict(max_width=limit,B_determinants=tests,positive=matches,units=counts)


def evidence(write):
    records,paths = path_check(11)
    result = dict(adjacent=paths, maps=maps_check(10), one_light=edge_check(8,4),
                  positive_offset=offset_example())
    out = io.StringIO()
    table = csv.writer(out,lineterminator='\n')
    table.writerow(('N','light_rows','heavy_rows','magnitude','gap_index','sets'))
    table.writerows(records)
    outfiles = {'path-histogram.csv':out.getvalue(),
                'path-lists.json':json.dumps(result,indent=2,sort_keys=True)+'\n'}
    for name,value in outfiles.items():
        path = DATA/name
        if write:
            path.write_bytes(value.encode())
        require(path.read_bytes() == value.encode(), name)
    print(json.dumps(result,sort_keys=True))
    print('OK  Original B recurrences, unordered lists, both inverse maps and tails.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true',help='Regenerate the two records.')
    evidence(cli.parse_args().write)
