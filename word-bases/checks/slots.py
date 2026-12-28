"""Independent check of the slot construction and the extra short lists.

Generate every assignment by choosing the weight in each slot, then
expand the short exceptions. Compare with the complete catalogue
through width eight. No indexing algorithm from the browser is used.
"""
from collections import defaultdict
import csv
from hashlib import sha256
from itertools import groupby, product
from math import comb, factorial
import sys

sys.dont_write_bytecode = True
from few import EV, pieces, profiles, certify, require


def slot_count(c):
    """Count assignments by giving each group its slots in increasing weight order."""
    cnt = 1
    prev = 0
    for h, items in groupby(c):
        count = len(list(items))
        cnt *= comb(h+1-prev, count)
        prev += count
    return cnt


def local(c):
    """Recognize the complete factors without the browser's planner."""
    for a,b,kind in pieces(c):
        r = b-a
        if kind == 'other':
            key = tuple(h-a for h in c[a:b])
            if r >= 4 and key in ((2,)+(r-1,)*(r-1), (2,2)+(r-1,)*(r-2)):
                kind = 'short' if r<=5 else 'three'
        yield a,b,kind


def bound(c):
    v = slot_count(c)
    exact = True
    for a,b,kind in local(c):
        if kind == 'triple':
            v *= 2
        elif kind == 'short':
            require(v%3==0,'short slot factor')
            v = v//3 * (5 if b-a==5 else 9 if c[a]==c[a+1] else 7)
        elif kind == 'other':
            exact = False
    return v,exact


def short_table():
    table = defaultdict(list)
    with (EV/'three-short.csv').open(encoding='utf-8-sig',newline='') as f:
        for row in csv.DictReader(f):
            key = (int(row['width']),int(row['light_rows']))
            table[key].append(tuple(map(int,row['zero_labels'].split())))
    require(sum(map(len,table.values()))==26,'short table')
    return table


SHORT = short_table()


def by_slots(n):
    out = defaultdict(set)
    for assigned in product(*(range(i, n) for i in range(n))):
        tags = tuple(sorted((h, h-i) for i, h in enumerate(assigned)))
        c = tuple(h for h, _ in tags)
        out[c].add(tags)
    require(sum(map(len, out.values())) == factorial(n), 'slot total')
    return out


def extra(c, assigned):
    """Replace the slot lists on length-three, -four and -five exceptions."""
    values = set(assigned)
    for a,b,kind in local(c):
        if kind not in ('triple','short'):
            continue
        if kind == 'triple':
            opts = ((1,0,1),(0,0,2),(1,0,2),(1,1,2))
            num = 2
        else:
            opts = SHORT[b-a,2 if c[a]==c[a+1] else 1]
            num = 3
        choices = {tuple(zip(c[a:b],v)) for v in opts}
        require(all(t[a:b] in choices for t in values),'incomplete local table')
        prev = len(values)
        values = {t[:a]+u+t[b:] for t in values for u in choices}
        require(len(values)*num==len(opts)*prev,'incorrect product')
    return values


def catalogue():
    with (EV/'single-pool.csv').open(encoding='utf-8-sig', newline='') as f:
        pool = [(int(row['relative_weight']), int(row['zero_height'])) for row in csv.DictReader(f)]
    out = defaultdict(set)
    with (EV/'single-lists.csv').open(encoding='utf-8-sig', newline='') as f:
        for row in csv.DictReader(f):
            v = tuple(pool[int(i)] for i in row['row_ids'].split())
            out[tuple(h for h, _ in v)].add(v)
    return out


def check():
    saved = catalogue()
    profile_total = complete_total = known_total = example_total = 0
    report = ['width,profiles,complete_profiles,complete_sets,constructed_sets,slot_assignments,sha256']
    for n in range(1, 9):
        slots = by_slots(n)
        data = []
        finished = known = 0
        for c in profiles(n):
            generated = extra(c, slots[c])
            count, exact = bound(c)
            require(count == len(generated) and generated <= saved[c], 'product mismatch')
            if exact:
                require(generated == saved[c], 'wrong exact claim')
                finished += 1
                known += count
            for v in generated:
                xs, signs = certify(c, v, 0)
                require(tuple(sorted(xs)) == xs, 'code order')
                data.append(' '.join(map(str, c))+'|'+' '.join(map(str, xs))+'|'+
                            ' '.join(map(str, signs)))
        require(len(set(data)) == len(data), 'duplicate catalogue row')
        digest = sha256(('\n'.join(sorted(data))+'\n').encode('ascii')).hexdigest()
        report.append(f'{n},{len(slots)},{finished},{known},{len(data)},{factorial(n)},{digest}')
        profile_total += len(slots)
        complete_total += finished
        known_total += known
        example_total += len(data)
    print(*report, sep='\n')
    print(f'Exact product rule: {complete_total} of {profile_total} profiles, {known_total} complete sets.')
    print(f'All {example_total} constructed sets occur in the catalogue and pass three determinants.')


if __name__ == '__main__':
    check()
