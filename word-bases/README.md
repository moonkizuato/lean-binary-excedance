# 二进制词的幺模基与首次新增

**研究阶段稿 · Binary word bases and first arrivals**

[![Verify word bases](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml/badge.svg?branch=main)](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml)

从二进制词构成的行列式出发，把矩阵向右平移一列，哪些行列式为 ±1 的词集是第一次出现的？这里给出可检验的构造、计数和边界。论文保留匿名审阅稿格式，末页说明 AI 辅助范围。尚未确认历史首创性，也未经独立同行评审。

## 一分钟看结果

在每个词至多含一个零、只取两个相邻权重的模型中，宽度为 $N$，重行数为 $H$，轻行数为 $q=N-H$。记 $A_{N,H}$ 为从偏移 0 到 1 首次新增的无序词集数，$A_N=\sum_H A_{N,H}$。

| 结论 | 可核对的证据 |
|---|---|
| 固定 $H$ 时，新增数随宽度无界当且仅当 $H\ge 4$。$H=3$ 时仅在 $N=6$ 新增一组。 | [分类证明](output/pdf/first-arrivals.pdf) · [Lean](lean/WordBases/ShiftThreshold.lean) |
| 固定轻行数上界后，充分大宽度的首次偏移只会继承旧解。给出了可计算的截止值。 | [整数证明](output/pdf/light-cutoff.pdf) · [截止值](lean/WordBases/LightCutoff.lean) · [双重对数](lean/WordBases/LightDyadic.lean) |
| 错位反射在无限多个宽度上给出黄金比例下界。$N=305$ 至少新增 $1.4419\times10^{39}$ 组。 | [构造与例子](output/pdf/displaced-reflection.pdf) · [Lean](lean/WordBases/GoldenLimit.lean) · [按高度计数](evidence/golden-heights.csv) |
| 长度 $L$ 的两段标记划分逐位相加，同一个向量至多有 $(2^{L+1}+(-1)^L)/3$ 对有序原像。仅全 2 向量取等。 | [局部精确公式](lean/WordBases/FoldPairMaximum.lean) · [带权估计](lean/WordBases/FoldPairAtom.lean) · [小规模穷举](evidence/concentration-fibers.csv) |

## 仍需区分的证明层次

$$
\frac{1+\sqrt5}{2}\le\limsup_{N\to\infty}A_N^{1/N}
\le\frac{5+\sqrt5}{4}.
$$

下界有 [Lean 整数比较](lean/WordBases/GoldenLimit.lean)。对每个小于黄金比例的正有理数 $a/b$，都存在任意大的宽度和相应的高度，使 $b^N A_{N,H}>a^N$。右端约为 1.809017，限制在偶数宽度时上界约为 1.690983。两个分析上界均为[纸面推导](output/pdf/pascal-concentration.pdf)，用到了 Shmerkin 的自相似测度维数定理。第 17 至 20 页另给出独立的初等上界 2.2297。精确增长率仍待确定。

[早期密度稿](output/pdf/arrival-density.pdf) 说明新增数相对于初始数的比例如何衰减。该稿的总量上下界已由后两份新稿改进。全部构造数字都是下界，只有注明穷举的有限范围给出精确计数。

## English summary and replication

This directory contains a standalone Lean project with its own pinned dependencies. It includes the supporting results from the parent repository so the proof export can be replayed as a whole. The [extension workflow](../.github/workflows/word-bases.yml) runs the finite checks and the default Lean proof replay. The six-checker run and the additional fresh replay are local. The original root workflow stays separate.

For each interlacing key $1\le t_1<y_1\le\cdots\le t_H<y_H\le N+1$, let $y_0=0$. A first arrival corresponds exactly to a key whose score satisfies

$$
\left|\sum_{j=1}^{H}(y_j-y_{j-1})(-1)^{t_j}\binom N{t_j}\right|=1.
$$

Start with the [first-arrival reduction](output/pdf/first-arrivals.pdf), then [displaced reflection](output/pdf/displaced-reflection.pdf) and [concentration](output/pdf/pascal-concentration.pdf). The asymptotic upper bounds and the real-limit passage are paper arguments. The local multiplicity theorem, the rational lower bound and the effective cutoff have Lean proofs. No assertion of priority is intended.

From this directory, using Lean 4.36.0 and Python 3.10 or later, run the following commands. The first build requires access to the pinned mathlib packages and the corresponding toolchain.

```sh
cd lean
lake exe cache get
lake build
python audit_environment.py
python replay.py
cd ..
python -B checks/golden.py
python -B checks/sparse.py
python -B checks/concentration.py
```

The saved [six-checker log](evidence/replay.log) covers 469 modules and 3,239 named theorem roots, including 614 private results. Of these, 2,404 belong to WordBases. Only the standard dependencies `propext`, `Classical.choice` and `Quot.sound` occur at the roots. A [fresh replay](evidence/fresh.log) also completed. For the full, memory-intensive audit run `python replay.py --all` followed by `lake env leanchecker --fresh WordBases` inside [lean](lean). The full external checkers may need tens of gigabytes of memory. The single default checker is the smaller option.

The [witness file](evidence/golden-witnesses.json) includes three checks of original word matrices at width 305. The three scripts above use Python integers and fractions. Run `python -B checks/shift_counts.py` for the earlier census and add `--native` to compare the C++ and Rust implementations. The [TeX sources](notes) are supplied with the papers. PDF framing uses the Python packages pypdf and reportlab.
