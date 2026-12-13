# 二进制数位与排列的越位集合

[English proof notes](PROOFS.md) · [定理与公理清单](Audit.lean) · [验证记录](VERIFICATION.md)

本项目研究 OEIS 中一组由 Mikhail Kurkov 提出的猜想。核心对象是一个排列中满足 $\pi(i)>i$ 的位置集合。用二进制数记录这些位置，就能把排列计数、二项式系数的奇偶性、有限差分和两类 Stirling 数放在同一套计算中。

**最容易手算的结果是 [A373183 第 5 条](https://oeis.org/A373183) 的反例。** 取 $(n,k,m,q)=(0,2,1,0)$。此时求和只含两项，两个系数都是 1。左边为 $\mathrm{A329369}(0)+\mathrm{A329369}(2)=1+3=4$，右边为 $2!\,\mathrm{A357990}(0,2)=2$。这里 $q<2^m$ 仍然成立。

我们在 Lean 中证明了两族反例和一个修正定理。令 $\ell(x)$ 为二进制长度，取 $\ell(0)=0$，并记原式左右两端为 $L$、$R$。当 $k>0$ 且 $0\le q<2^m$ 时，

$$
L=k^{\ell(n)+m-\ell(2^mn+q)} R.
$$

在这个范围内，**原等式成立当且仅当** $n>0$、$k=1$ 或 $\ell(q)=m$ 至少有一项成立。证明见 [Correction.lean](SequenceProofs/Correction.lean) 和 [Classification.lean](SequenceProofs/Classification.lean)。允许后缀进位时，还存在前缀非零的反例。

## 结果索引

| 原始问题 | 经 Lean 验证的结论 | 代码 |
|---|---|---|
| [A284005](https://oeis.org/A284005) 2023-03-10 与 [A329369](https://oeis.org/A329369) 评论中的逆变换 | 对所有 $n\ge0$ 证明模二二项式变换及带符号逆式。只有二项式系数取模 | [Transform](SequenceProofs/Transform.lean) |
| A329369 公式 2 | 删除最高位后，按剩余零位求和的递推对 $n>0$ 成立 | [ZeroBits](SequenceProofs/ZeroBits.lean) |
| A329369 公式 3 与 [A357990](https://oeis.org/A357990) | 差分表第一列等于严格越位集合的排列数，并给出整张表的子集公式 | [Difference](SequenceProofs/Difference.lean) |
| A329369 公式 9 | 证明辅助数组的对角线公式和带符号第一类 Stirling 数的推广式，越界列取零 | [FactorialBasis](SequenceProofs/FactorialBasis.lean) · [Stirling](SequenceProofs/Stirling.lean) |
| [A379817](https://oeis.org/A379817) 的四条猜想 | 证明线性系统在有理数上有唯一解、系数公式、分母 $((k+1)!)^2$、全一数行及反向递推 | [Interpolation](SequenceProofs/Interpolation.lean) · [A379817](SequenceProofs/A379817.lean) |
| A373183 公式 4 和 6 | 证明普通及上升阶乘初值的反向系数表示，包括 $d(n,1,1)=\mathrm{A341392}(n)$ | [Reversed](SequenceProofs/Reversed.lean) · [Edges](SequenceProofs/Edges.lean) |
| A373183 公式 5 | 原式错误。给出反例、两族无限反例、修正公式以及不进位时的充要条件 | [Correction](SequenceProofs/Correction.lean) · [Classification](SequenceProofs/Classification.lean) |
| A373183 公式 9，2026-06-21 | 证明带额外项的帕斯卡递推对所有 $m,k\ge0$、$q>0$ 成立，且零列也相符 | [A373183](SequenceProofs/A373183.lean) |

### 需要说清的初值

A329369 公式 9 和 A379817 最后一条共用一个辅助递推。若把原文的 $n>0$ 同时用于奇数行和偶数行，就会遗漏第 1 行。我们采用奇数行在 $n=0$ 也成立的自然解释，因此 $c(1,1)=1$，且 $j>1$ 时 $c(1,j)=0$。

[Boundary.lean](SequenceProofs/Boundary.lean) 还证明了更精确的结论。即使只要求正父行递推，对角线等式以及反向数组等式各自都与这组缺失的初值等价。文件给出了满足受限规则、但不满足对角线等式的具体数组。

## 从排列定义读起

取 $n=6=(110)_2$，在四个元素的排列中，两位 1 对应第 1、2 个位置。要求越位位置恰好为这两个位置，共有 7 个排列。只要求越位位置包含在这两个位置中，共有 18 个排列。按实际越位集合分组后，

$$
\mathrm{A284005}(6)=18=1+3+7+7
=\sum_{j\in\{0,2,4,6\}}\mathrm{A329369}(j).
$$

子集对应的四个下标，恰好是 $\binom{6}{j}$ 为奇数的四个下标。一般证明先用[插入最小元的双射](SequenceProofs/Permutations.lean)计算允许越位的排列数，再用 [Lucas 定理和容斥](SequenceProofs/Transform.lean)识别正逆变换。补前导零不影响这个排列数，Lean 中的 `width_independent` 给出了任意允许长度的证明。

## 复现

项目固定使用 Lean 4.36.0 和 mathlib v4.36.0。安装带 Lake 的 Lean 工具链和 Git 后，在项目根目录运行以下命令。首次获取依赖需要网络。

```sh
lake exe cache get Mathlib.Data.Nat.Choose.Lucas Mathlib.GroupTheory.Perm.Fin Mathlib.Data.Nat.Size Mathlib.Data.Nat.Log Mathlib.Combinatorics.Colex Mathlib.Combinatorics.Enumerative.Stirling Mathlib.Algebra.BigOperators.Group.Finset.Powerset Mathlib.Data.Fintype.Perm Mathlib.Data.Fin.Rev Mathlib.Tactic.Ring Mathlib.RingTheory.Polynomial.Basic
lake build
lake env lean -DwarningAsError=true Audit.lean
```

运行 `python replay.py --all` 可导出全部定理并调用六个检查程序。运行 `python verify.py` 可执行独立数值核对，包括枚举 1 至 10 个元素的所有排列。两个 Python 脚本仅使用标准库。Lean 证明不依赖数值脚本。

## 证据和边界

- [验证记录](VERIFICATION.md) 列出了 21 个模块、228 个定理和导出检查的范围。只使用 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。
- “猜想”指所引 OEIS 版本中的标注。文献检索无法证明世界范围内尚无证明。本项目不主张首证，也不代表 OEIS 或期刊审稿结论。
- 已有工作包括 Ehrenborg 与 Steingrímsson 的[排列越位集合论文](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf)，尤其是引理 6.1 和定理 6.3。已有的相关形式化、不同题目之间的区别以及出处列于[证明笔记](PROOFS.md#sources-and-scope)。
- 本项目由 OpenAI Codex 辅助完成。题意与代码之间的对应仍值得人工复核。
