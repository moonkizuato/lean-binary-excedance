"""Rebuild the explicit Lean inverse certificates from evidence/rays.csv.
Supply an empty output directory to compare the source bytes independently.
No external packages are needed.
"""
from fractions import Fraction
from pathlib import Path
import argparse
import csv
from itertools import groupby
from verify import blocks

ROOT = Path(__file__).resolve().parents[1]


def inverse(words):
    """Gauss-Jordan elimination with exact fractions. Fail on nonintegral entries."""
    n = len(words)
    a = [list(map(Fraction, blocks(w, n))) + [Fraction(i == j) for j in range(n)]
         for i, w in enumerate(words)]
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        p = a[i][i]
        a[i] = [q/p for q in a[i]]
        for j in range(n):
            if i != j:
                p = a[j][i]
                a[j] = [q-p*d for q, d in zip(a[j], a[i])]
    if not all(x.denominator == 1 for row in a for x in row):
        raise ValueError("nonintegral inverse")
    return [list(map(int, row[n:])) for row in a]


def vec(values):
    return '![' + ','.join(map(str, values)) + ']'


def mat(rows):
    return '![' + ',\n      '.join(map(vec, rows)) + ']'


def module(n, records):
    code = [f"""module
public import WordBases.Rays

/-! Explicit integer inverse certificates in arity {n}.
Reproducible with checks/generate_rays.py. The kernel checks each matrix product. -/
@[expose] public section
namespace WordBases
namespace Rays
open Multiplicity
"""]
    seeds = []
    for i, item in enumerate(records):
        b = tuple(map(int, item['weights'].split()))
        r, s = int(item['suffix']), int(item['width'])
        anchors = list(map(int, item['anchors'].split()))
        w = [(1 << s) + r, *anchors]
        v = [(4 << s) + r, *anchors]
        order = sorted(range(n), key=lambda j: w[j].bit_count())
        name = f"{n}_{i}"
        seeds.append(vec(b))
        code.append(f"""private def model{name} : Model {n-1} :=
  ⟨{s},{r},{vec(anchors)},{vec(order)}⟩

private def left{name} : Matrix (Fin {n}) (Fin {n}) ℤ := Matrix.of
    {mat(inverse(w))}

private def right{name} : Matrix (Fin {n}) (Fin {n}) ℤ := Matrix.of
    {mat(inverse(v))}

set_option maxHeartbeats 8000000 in
private theorem seed{name} : (fiber {vec(b)}).Infinite := by
  refine certified (a := model{name}) ?_ left{name} right{name} ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel
""")
    data = ',\n    '.join(seeds)
    code.append(f"""def seeds{n} : List (Fin {n} → ℕ) :=
  [ {data} ]

theorem covers{n} {{b : Fin {n} → ℕ}} (h : b ∈ seeds{n}) : (fiber b).Infinite := by
  simp only [seeds{n},List.mem_cons,List.not_mem_nil,or_false] at h""")
    if len(seeds) == 1:
        code.append(f"  subst b\n  exact seed{n}_0")
    else:
        code.append("  rcases h with " + " | ".join(["rfl"] * len(seeds)))
        code.extend(f"  · exact seed{n}_{i}" for i in range(len(seeds)))
    code.append("\nend Rays\nend WordBases\n")
    return '\n'.join(code)


def sources():
    with (ROOT/'evidence/rays.csv').open(newline='', encoding='utf-8') as f:
        records = list(csv.DictReader(f))
    for n, group in groupby(records, key=lambda row: int(row['arity'])):
        yield f'Ray{n}.lean', module(n, list(group))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for name, text in sources():
        with (args.directory/name).open("x", encoding="utf-8", newline="\n") as out:
            out.write(text)
        print(name)
