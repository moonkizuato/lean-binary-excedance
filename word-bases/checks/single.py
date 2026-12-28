"""One zero per word, simultaneously at every offset (widths 1 to 8).

The default run validates every catalogue entry and regenerates the
statistics. With --cpp and/or --rust, rerun the finite searches as well.
"""
import argparse
from collections import Counter
from functools import lru_cache
from math import comb, lcm
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from verify import ROOT, blocks, triangle, det, require

EVIDENCE = ROOT / 'evidence'
WIDTHS = range(1, 9)
LANGS = ('cpp', 'rust')
EXCEPTION = (4, 26, 33, 35, 39, 40, 69, 72)


@lru_cache(None)
def pool(n):
    """row ID = position in the list ordered by (relative weight, zero height)."""
    mod = 1
    rows = []
    for i in range(n):
        mod = lcm(mod, i+1)
        for k in range(mod):
            if mod % (k+1) == 0:
                rows.append((i, k, [comb(k+1, i-j+1) if j <= i else 0 for j in range(n)]))
    return rows


def code(i, k, m):
    # At offset m the word has weight m+i. k=0 denotes the pure word.
    w = i+m
    require(k <= w, 'offset too small')
    return (1 << w)-1 if not k else (1 << (w+1))-1-(1 << (w-k))


def ints(values):
    return ' '.join(map(str, values))


def earliest(rows):
    return max([0]+[k-i for i, k, _ in rows])


def valid_indices(ids, n):
    require(len(ids) == n and all(0 <= u < len(pool(n)) for u in ids), 'row index')
    require(all(x < y for x, y in zip(ids, ids[1:])), 'repeated or unordered row')


def read_list(text):
    lines = iter(text.splitlines())
    require(next(lines) == 'width,offset,row_ids,det', 'list header')
    data = {n: {} for n in WIDTHS}
    previous = (0, ())
    for line in lines:
        n, m, s, sign = line.split(',')
        n, m, sign = int(n), int(m), int(sign)
        require(n in data and abs(sign) == 1, 'width or sign')
        ids = tuple(map(int, s.split()))
        valid_indices(ids, n)
        require((n, ids) > previous, 'list order')
        require(m == earliest([pool(n)[a] for a in ids]), 'birth offset')
        data[n][ids] = sign
        previous = n, ids
    return data


def records(n, log):
    lines = log.strip().splitlines()
    require(lines[0] == f'width,{n},{len(pool(n))}', 'search header')
    require(lines[-2].startswith('visited,'), 'missing depth counts')
    visits = tuple(map(int, lines[-2].split(',')[1:]))
    require(len(visits) == n+1 and visits[0] == 1 and min(visits) > 0, 'depth counts')
    require(lines[-1] == f'hits,{len(lines)-3}' and len(lines)-3 <= visits[-1], 'hit count')
    ids = set()
    for line in lines[1:-2]:
        require(line.startswith('set,'), 'bad record')
        key = tuple(map(int, line[4:].split(',')))
        valid_indices(key, n)
        require(key not in ids, 'duplicate set')
        ids.add(key)
    return ids, visits


def cpp_or_rust(lang, native, folder):
    exe = Path(folder)/('rows.exe' if os.name == 'nt' else 'rows')
    if lang == 'cpp':
        args = [os.environ.get('CXX', 'g++'), '-std=c++17', '-O3', '-Wall', '-Wextra', '-pedantic']
        if native:
            args.append('-march=native')
    else:
        args = [os.environ.get('RUSTC', 'rustc'), '--edition=2021', '-Dwarnings', '-O']
        if native:
            args += ['-C', 'target-cpu=native']
    source = Path(__file__).with_suffix('.cpp' if lang == 'cpp' else '.rs').resolve()
    subprocess.run(args+[str(source), '-o', str(exe)], check=True, cwd=folder)
    for n in WIDTHS:
        raw = subprocess.check_output([str(exe), str(n)], text=True, cwd=folder)
        yield n, records(n, raw)


def false_positive():
    rows = [pool(8)[a] for a in EXCEPTION]
    d = det([v for i, k, v in rows])
    require(d == -188673618258125 and d % (2**31-1) == 1, 'modular example')
    return d


def verify_report(n, lang, raw, visits, data):
    keys = data[n].keys()
    extra = {EXCEPTION} if n == 8 and lang == 'rust' else set()
    require(raw-keys == extra and not keys-raw, 'catalogue disagreement')
    if extra:
        false_positive()
    return f'{n},{lang},{ints(visits)},{len(raw)},{len(keys)}'


def exact_small(n):
    """Check small widths directly. Reject only dependent binary prefixes."""
    rows = pool(n)
    out = {}
    # A span is the set of binary sums of the chosen rows. No pivot rule.
    bit = [sum((a % 2) << j for j, a in enumerate(v)) for _, _, v in rows]

    def walk(ids, span, start):
        need = n-len(ids)
        for a in range(start, len(rows)+1-need):
            u = bit[a]
            if u in span:
                continue
            child = ids+(a,)
            if need == 1:
                d = det([rows[r][2] for r in child])
                if abs(d) == 1:
                    out[child] = d
            else:
                walk(child, span | {t ^ u for t in span}, a+1)
    walk((), {0}, 0)
    return out


@lru_cache(None)
def direct(m, n, i, k):
    x = code(i, k, m)
    require(x.bit_count() == i+m and x.bit_length() <= i+m+1, 'word length')
    return blocks(x, m+n)[m:]


def check_row(n, a, m):
    i, k, v = pool(n)[a]
    # Cross-check the ordinary row transformation with a direct B recurrence.
    # Column j corresponds to power m+j+1. Signed Stirling numbers of
    # the second kind convert each monomial to rising factorials.
    values = direct(m, n, i, k)
    for j in range(n):
        calc = sum((-1)**(i+t) * v[t] * stirling(m+t+1, m+j+1) for t in range(j, n))
        require(calc == values[j], 'ordinary-to-block conversion')


@lru_cache(None)
def stirling(a, b):
    if b > a or b <= 0:
        return int(a == b == 0)
    if b == a:
        return 1
    return stirling(a-1, b-1) + b*stirling(a-1, b)


def ledgers(data):
    table = ['width,pool,subsets,profiles,initial,stable,last_offset,arrivals']
    changes = ['width,offset,relative_weights,first_zeros,word_codes,det_B']
    profiles = ['width,relative_weights,initial,stable,last_offset']
    rows = ['id,relative_weight,zero_height,ordinary_ascending']
    for a, (i, k, v) in enumerate(pool(8)):
        rows.append(f'{a},{i},{k},{ints(v[:i+1])}')
    for n in WIDTHS:
        counts = Counter()
        grouped = {}
        tested = set()
        for ids, sign in data[n].items():
            chosen = [pool(n)[a] for a in ids]
            birth = earliest(chosen)
            require(det([v for i, k, v in chosen]) == sign, 'exact determinant')
            for a in ids:
                if (a, birth) not in tested:
                    check_row(n, a, birth)
                    tested.add((a, birth))
            c = tuple(i for i, k, v in chosen)
            counts[birth] += 1
            grouped.setdefault(c, Counter())[birth] += 1
            if birth:
                first = [k for i, k, v in chosen]
                words = [code(i, k, birth) for i, k, v in chosen]
                db = det([direct(birth, n, i, k) for i, k, v in chosen])
                dt = det([triangle(x, n+birth)[birth:] for x in words])
                require(abs(db) == abs(dt) == 1, 'late arrival in B or T')
                require(any(x % 2 == 0 for x in words), 'not a new set')
                changes.append(f'{n},{birth},{ints(c)},{ints(first)},{ints(words)},{db}')
        require(len(grouped) == comb(2*n, n)//(n+1), 'profile count')
        for c, bucket in sorted(grouped.items()):
            profiles.append(f'{n},{ints(c)},{bucket[0]},{sum(bucket.values())},{max(bucket)}')
        limit = max(counts)
        arrival = ints(counts[q] for q in range(limit+1))
        size = len(pool(n))
        table.append(f'{n},{size},{comb(size,n)},{len(grouped)},{counts[0]},{sum(counts.values())},{limit},{arrival}')
    return {'single-'+tag+'.csv': '\n'.join(lines)+'\n' for tag, lines in
            [('counts', table), ('arrivals', changes), ('profiles', profiles), ('pool', rows)]}


def read(name):
    return (EVIDENCE/name).read_text(encoding='utf-8-sig')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('cpp', 'rust', 'both', 'native'):
        parser.add_argument('--'+key, action='store_true')
    args = parser.parse_args()
    data = read_list(read('single-lists.csv'))
    for name, value in ledgers(data).items():
        require(read(name) == value, 'different '+name)
    print(read('single-counts.csv'), end='')
    for n in range(1, 7):
        require(data[n] == exact_small(n), f'Python enumeration n={n}')
    print('Direct Python enumeration through width 6 agrees.')
    print('Exact determinants checked:', sum(map(len, data.values())))
    print('Rust-only modular candidate rejected over Z:', false_positive())
    work = read('single-work.csv').splitlines()
    require(len(work) == 17 and len(set(work)) == 17, 'work transcript')
    for lang in LANGS:
        if args.both or getattr(args, lang):
            with TemporaryDirectory(prefix='one-zero-') as folder:
                for n, (raw, visits) in cpp_or_rust(lang, args.native, folder):
                    line = verify_report(n, lang, raw, visits, data)
                    require(line in work, 'different depth totals')
                    print(lang, n, 'exact list agrees')


if __name__ == '__main__':
    main()
