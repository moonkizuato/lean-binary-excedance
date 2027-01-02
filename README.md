# 二进制数位与排列的越位集合

[English overview](README_EN.md) · [英文证明笔记](PROOFS.md) · [主要定理与公理](Audit.lean) · [模块导航](SequenceProofs/README.md) · [复核记录](VERIFICATION.md)

[![Verify Lean proofs](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml)

本项目研究 OEIS 中一组由 Mikhail Kurkov 提出的猜想。核心对象是一个排列中满足 $\pi(i)>i$ 的位置集合。用二进制数记录这些位置，就能把排列计数、二项式系数的奇偶性、有限差分和两类 Stirling 数放在同一套计算中。

项目涵盖 [A329369](https://oeis.org/A329369) 公式栏的 10 条编号猜想及评论栏的 2 条猜想、[A373183](https://oeis.org/A373183) 的 9 条编号猜想，并研究 [A358612](https://oeis.org/A358612)、[A379817](https://oeis.org/A379817)、[A284005](https://oeis.org/A284005) 和 [A380971](https://oeis.org/A380971) 的相关公式。部分公式互为特例，也有已经发表或形式化的结果。下文分别列出证明、反例、边界约定和已有工作。

## 二进制词幺模基与首次新增

[读本、论文和证明](word-bases/README.md)现已整理成独立目录，含 22 篇匿名审阅稿、17 个离线读本和 5,332 条具名 Lean 定理，其中 4,497 条属于 WordBases。研究两种相邻权重且每个词至多有一个零的模型时，固定重行数的首次新增数无界当且仅当重行数至少为四。另有黄金比例增长下界和区间划分重数的精确公式。全局上界仍是纸面推导。

[![Verify word bases](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml/badge.svg?branch=main)](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/word-bases.yml)　[构造证明](word-bases/output/pdf/displaced-reflection.pdf) · [中文推导](word-bases/notes/golden.md) · [本地六路重放](word-bases/evidence/replay.log) · [下载项目并解压](https://github.com/moonkizuato/lean-binary-excedance/archive/refs/heads/main.zip)

[带权向量](word-bases/notes/marked.md)有两个临界点。全 2 向量从约 0.697814 起具有最快的长期增长率，从约 0.855600 起对所有长度都取到最大值。解压后可用 `word-bases/marked.html` 逐对查看拆法。

[三点例外的计数预测](word-bases/output/pdf/count-prediction.pdf)研究第二次换位出现三个网格点的累计次数。给平方根趋势加 1 再取整，极限命中率为 $40/93$。所有最优常数恰好组成区间 $[17/18,19/18]$。允许事后逐次拟合时，最小总变差可用一张 62 格的半整数方向表实现。长度 675,580,128 首次排除全部更短周期。见[主要定理](word-bases/lean/WordBases/FoldMixtureTheorem.lean)、[周期证明](word-bases/lean/WordBases/FoldMixtureDeadline.lean)、[中文说明](word-bases/notes/count-prediction.md)和[离线试算](word-bases/predict.html)。

[两个网格点](word-bases/output/pdf/two-grid-points.pdf)研究赢家的非零格数何时比极限预测提前增加。每次把权重增加 $1/(n-1)$，对任意固定 $K\ge2$，几乎所有长度的第 2 到第 $K$ 次换位都各有两个连续网格点严格落在实际与预测分界之间。从长度 675,000,001 到 $10^{12}$，第二次换位恰有 5,810,954 个长度出现三个点。见[主定理](word-bases/lean/WordBases/FoldAdvanceTheorem.lean)、[计数与反查](word-bases/lean/WordBases/FoldAdvanceInverse.lean)、[中文说明](word-bases/notes/two-grid-points.md)和[离线查询](word-bases/grid.html)。

[逐级换位稿](word-bases/output/pdf/cubic-switches.pdf)给出一个直接从纸带长度计算的保证。只要 $n-1\ge [32(K+2)]^3$，前 $K$ 次换位就会逐级发生，非零格数从两格依次增加到 $K+2$ 格，之后不会回落到更少的格数。例如长度 $10^{12}+1$ 至少保证 310 次。见[主定理](word-bases/lean/WordBases/FoldGrowingTheorem.lean)、[中文说明](word-bases/notes/cubic-switches.md)和[离线查询](word-bases/cubic.html)。

[提前换位频率稿](word-bases/output/pdf/early-frequency.pdf)研究第二次换位的真实分界与预测分界之间，四格赢家会不会再换一次。发生这种变化的长度具有自然密度 $16/81$。按长度计数和按序号反查各需一次整数平方根。归一化偏差在两类长度中都趋于同一个均匀分布。见[联合极限](word-bases/lean/WordBases/FoldFrequencyTheorem.lean)、[中文说明](word-bases/notes/early-frequency.md)和[离线读本](word-bases/frequency.html)。

[间距切换稿](word-bases/output/pdf/gap-switches.pdf)给出四格赢家每次换位的精确权重。从 $n=675\,000\,001$ 起，真实与预测的第二次换位点各有唯一的四格赢家。用[两次整数平方根](word-bases/lean/WordBases/FoldOrbitInteger.lean)就能算出两个外间距。在[离线读本](word-bases/gaps.html)中，把长度从 $10^{12}$ 改为 $10^{12}+1$，可以看到预测点之前多出的一次变化。

[四格最优向量稿](word-bases/output/pdf/four-sites.pdf)给出第二次换位附近的全部赢家。在 $0<z\le10^{-4}$ 且 $6.749\le(n-1)z^2\le6.751$ 时，最多只需比较四个向量。四格赢家的外间距有两个候选，四舍五入可能选错。见[分类定理](word-bases/lean/WordBases/FoldQuartetMaximum.lean)、[误差界](word-bases/lean/WordBases/FoldQuartetSeries.lean)和[离线读本](word-bases/quartet.html)。

[换位提前量稿](word-bases/output/pdf/transition-shift.pdf)给出了修正项。对第 $r$ 次换位，记 $N=n-1$。从第二次起，换位点比极限预测提前 $2/N+O_r(N^{-3/2})$，第一次的系数为 $2+2/\sqrt3$。[Lean 误差界](word-bases/lean/WordBases/FoldShiftedRate.lean)和[读本](word-bases/motion.html)可复核这一结论。

[非零格数稿](word-bases/output/pdf/support-switches.pdf)证明，对任意预先指定的前若干次换位，长度足够大后，最优向量的非零格数会[逐级增加](word-bases/lean/WordBases/FoldDiluteSequence.lean)。第 $r$ 次从 $r+1$ 格换到 $r+2$ 格的[权重误差界](word-bases/lean/WordBases/FoldDiluteTheorem.lean)为 $O_r(1/(n-1))$。短纸带会跳级。[离线读本](word-bases/switches.html)给出长度 8 的例子。

小权重下的[端点稿](word-bases/output/pdf/sparse-ends.pdf)给出两端向量[最后一次最优的长度](word-bases/lean/WordBases/FoldEndsCutoff.lean)。当 $0<z\le1/512$、$n\ge3$ 且 $(n-1)z^2\le11/2$ 时，已有[全部最优解](word-bases/lean/WordBases/FoldEndsWindow.lean)。在[离线试算](word-bases/ends.html)中取 $1/1231$，可见长度 8,272,323 的精确并列。

[有限最值稿](word-bases/output/pdf/marked-cuts.pdf)中的两类标记计数、[有限长度的充要条件与并列情形](word-bases/lean/WordBases/FoldPeakThreshold.lean)、[临界值以下长度 3 的唯一最大向量](word-bases/lean/WordBases/FoldPeakThreePeak.lean)都已有 Lean 证明。[增长率极限](word-bases/lean/WordBases/FoldSpaceLimit.lean)和[最优间距](word-bases/lean/WordBases/FoldSpacePhases.lean)覆盖任意正实权重。两个分界点之间，最大值与全 2 的比值在所有长度上[有统一上界](word-bases/lean/WordBases/FoldPeakComparison.lean)。

解压后打开 `word-bases/golden.html`，按序号查看宽度 305 的解。独立工作流核对清单、有限计算、编译环境和一次完整的 Lean 导出重放。根目录工作流继续验证原项目。

## 本次证明了什么

**[指定越位集合的 Gram 行列式](SHARP.md)。** 用 $E(w)$ 计数越位集合恰好由二进制词 $w$ 指定的排列。将 $v$ 按原长度倒序并逐位取反，记为 $v^*$。取 $k\ge2$ 个规范词（空词或以 1 开头的词），用 $E(x_a x_b^*)$ 组成方阵。词长不限，固定其中最大的 1 的个数为 $r$。若 $r<k-1$，行列式恒为零。否则[最小正值](Sharp/Attainment.lean)为

$$
\mathcal M_{k,r}=\left(\prod_{i=0}^{k-2}i!(i+1)!\right)
\sum_{i=k-1}^{r}i!(i+1)!\,S(r+1,i+1)^2,
$$

其中 $S$ 是第二类 Stirling 数。取全一词 $1^0,1^1,\ldots,1^{k-2},1^r$ 即可达到，$1^0$ 表示空词。[取等定理](Sharp/Equality.lean)也覆盖权重重复的词族。例如 $k=2,r=5$ 时，原有阶乘下界为 $86\,400$，精确值为 $1\,441\,922$，只在空词与 `11111` 这一对上达到。见[中文推导](MIRROR.md#任意阶的最小正行列式)、[英文证明与复现](SHARP.md)及 [Lean 入口](Sharp.lean)。

**[从多项式的一个系数读出另一张表](MIRROR.md)。** 把一个正整数切成非空前缀 $q$ 和 $w$ 位后缀 $t$。设 $p=\lfloor q/2\rfloor$，$h$ 是 $q$ 的二进制 1 的个数，$D_w(t)$ 把后缀按原宽度倒序并逐位取反。若 $P_n$ 是 A329369 第 10 条的多项式，则

$$
[X^p]P_{2^wq+t}(X)=\mathrm{A284005}(p)\,h!\,\mathrm{A379817}(D_w(t),h-1).
$$

例如固定前缀 `11`，后缀遍历 `00` 至 `11`，一次项系数依次为 $12,4,8,0$。公式同时给出一整组系数的[最大公约数](SequenceProofs/PrefixDivisor.lean)和[总和](SequenceProofs/ColumnTotals.lean)。进一步证明了非零系数按幂次排序后的对数凹性，精确刻画等号情形，并给出[两族并列峰值](SequenceProofs/TagTies.lean)。A379817 的行还能恢复输入，见[拼接恒等式和严格不等式](MIRROR.md#拼接恒等式)。

**[A380971 两条猜想的成立范围和修正](A380971.md)。** 第一条对非负整数 $m,k$ 恰在 $m=0$ 时成立，其余情形右侧偏小。第二条在 $0\le k<n$ 内恰在 $n=k+1$ 时成立，其余情形右侧偏大。两条修正式都已在 [Lean 中证明](SequenceProofs/A380971.lean)，分别适用于原题的全部参数。Roland 与 Codex 已给出[两条修正式的文字证明](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/kurkov-en.pdf)和[两个反例的 Lean 证明](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/A380971.lean#L78-L91)。

**[查重结果](PRIOR_WORK.md)。** Zixuan He 的[预印本](https://doi.org/10.5281/zenodo.25120614)已证明 A329369 第 8 至 10 条和 A379817 四条。MathOverflow 434911 已有[完整文字证明](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/mathoverflow-434911.pdf)，A373183 九条都有[此前的形式化记录](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/solutions/A373183.md)。下文保留原式、反例和不同推导，方便核对。尚未检索到对应证明的结果也不据此主张首证。

## 其他问题的形式化与化简

**[MathOverflow 434911](https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1) 的原式与化简。** 将 $n$ 个连续的 1 中从右数第 $p$ 位清零（从 0 开始），在末尾追加 $m$ 个零。这个数对应的排列计数可以只用第二类 Stirling 数 $S$ 和二项式系数写成

$$
a\!\left(2^m(2^n-2^p-1)\right)
=\sum_{i=1}^{n}(-1)^{n-i}i!\,i^m
\left(S(n+1,i)-\sum_{j=0}^{p}\binom pj S(n-p+j,i-1)\right).
$$

这里 $0\le p<n$ 且 $m\ge0$。Lean 从题目给出的递推出发，证明了原式、上面的化简式及二者的系数逐项相等。可从[中文推导与手算例子](MO434911.md)或[完整定理陈述](SequenceProofs/MO434911.lean)读起。

**最容易手算的结果是 [A373183 第 5 条](https://oeis.org/A373183) 的反例。** 取 $(n,k,m,q)=(0,2,1,0)$。此时求和只含两项，两个系数都是 1。左边为 $\mathrm{A329369}(0)+\mathrm{A329369}(2)=1+3=4$，右边为 $2!\,\mathrm{A357990}(0,2)=2$。这里 $q<2^m$ 仍然成立。

[同一反例和分段修正](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A373183.lean#L425-L488)已见于更早的 Lean 证明。本项目给出两族反例和一个修正定理。令 $\ell(x)$ 为二进制长度，取 $\ell(0)=0$，并记原式左端为 $L$，右端为 $R$。当 $k>0$ 且 $0\le q<2^m$ 时，

$$
L=k^{\ell(n)+m-\ell(2^mn+q)} R.
$$

在这个范围内，**原等式成立当且仅当** $n>0$、 $k=1$ 或 $\ell(q)=m$ 至少有一项成立。证明见 [Correction.lean](SequenceProofs/Correction.lean) 和 [Classification.lean](SequenceProofs/Classification.lean)。允许后缀进位时，还存在前缀非零的反例。

**A329369 第 10 条里的非零项可以按二进制前缀定位。** 取 $n=12=(1100)_2$，将辅助数组第 0 列的数乘上 $x^n$ 后，对角线上得到

$$
7+12x+12x^3.
$$

系数和为 $31$。为什么跳过了 $x^2$？因为 $1100$ 中有两个零，要依次取长度 $0,1,2$ 的前缀。空前缀、 $1$ 和 $11$ 的值正好是 $0,1,3$。对一般的 $n$，我们证明了非零项的幂次全部由这一规则给出，系数都是正整数。证明见 [TaggedAux](SequenceProofs/TaggedAux.lean) 和 [TagCoefficients](SequenceProofs/TagCoefficients.lean)。

## 按原题查找

### A329369 与二项式变换

| 原始问题 | Lean 结论 | 代码 |
|---|---|---|
| 评论 1 | 单行棋盘上，黑格向右、白格向左、终点为白格的遍历路径与指定越位集合的排列等数 | [VisitOrder](SequenceProofs/VisitOrder.lean) · [RookTours](SequenceProofs/RookTours.lean) |
| 评论 2 与 A284005 的 2023 年 3 月公式 | 证明模二二项式变换和带符号逆变换。只有二项式系数取模 | [Transform](SequenceProofs/Transform.lean) |
| 公式 1 | 按 1 的位置压缩后的分段乘积和等于上述逆变换 | [Compressed](SequenceProofs/Compressed.lean) |
| 公式 2 | 按剩余零位求和的递推，含 $n=1$ 的边界 | [ZeroBits](SequenceProofs/ZeroBits.lean) |
| 公式 3 | 排列计数等于 [A357990](https://oeis.org/A357990) 的第一列 | [Difference](SequenceProofs/Difference.lean) |
| 公式 4 | 证明使用 A358612 的阶乘幂和公式 | [RisingExpansion](SequenceProofs/RisingExpansion.lean) |
| 公式 5 | 证明把二进制全一串中一位清零的公式，允许清零首位。阶乘除法在有理数中进行 | [OneHole](SequenceProofs/OneHole.lean) · [简化式](SequenceProofs/SingleGapFormula.lean) |
| 公式 6 | **原文的无限制范围错误。** $n=2,m=0,q=1$ 时等式两边分别为 $1$ 与 $7$。限定 $0\le q<2^m$ 后成立 | [BitRecurrence](SequenceProofs/BitRecurrence.lean) |
| 公式 7 | 按 1 的个数汇总，得到 [A008292](https://oeis.org/A008292) 欧拉数 | [Eulerian](SequenceProofs/Eulerian.lean) |
| 公式 8 | 证明三重和，并补出末项 $L(m,m,q)=[q=m]$，含指数为零的情况 | [TrailingBlocks](SequenceProofs/TrailingBlocks.lean) |
| 公式 9 | 补全首行后，证明对角线公式和带符号第一类 Stirling 数推广式，越界列取零 | [FactorialBasis](SequenceProofs/FactorialBasis.lean) · [Stirling](SequenceProofs/Stirling.lean) |
| 公式 10 | 补全同样的首行后，证明带幂次标记的递推、系数和、正整数性及精确幂次 | [TaggedAux](SequenceProofs/TaggedAux.lean) |

### A373183 行多项式

| 编号 | Lean 结论 | 代码 |
|---|---|---|
| 1 | 证明由最低有效 1 控制的三项递推，适用于 $n>0$ | [BitRecurrence](SequenceProofs/BitRecurrence.lean) |
| 2 | 证明 Lecras 在 2026 年订正的版本，要求 $0\le q<2^m$。这与 A329369 公式 6 的修订版相同 | [BitRecurrence](SequenceProofs/BitRecurrence.lean) |
| 3 | 证明按首段连续 1 和随后的 0 递推时解存在且唯一，并给出系数边界的充要条件 | [LeadingBlocks](SequenceProofs/LeadingBlocks.lean) · [LevelBoundary](SequenceProofs/LevelBoundary.lean) |
| 4 和 6 | 证明普通及上升阶乘初值的反向系数公式，包括 $d(n,1,1)=\mathrm{A341392}(n)$ | [Reversed](SequenceProofs/Reversed.lean) · [Edges](SequenceProofs/Edges.lean) |
| 5 | **原式错误。** 给出两族反例、修正因子和不进位时原式成立的充要条件 | [Correction](SequenceProofs/Correction.lean) · [Classification](SequenceProofs/Classification.lean) |
| 7 和 8 | 证明带符号 Stirling 数求和式，涵盖行尾以外的零列 | [StirlingCoefficients](SequenceProofs/StirlingCoefficients.lean) |
| 9 | 证明带额外项的帕斯卡递推，对所有 $m,k\ge0$ 且 $q>0$ 成立，且零列也相符 | [A373183](SequenceProofs/A373183.lean) |

### 两个相关三角表

- [A358612](https://oeis.org/A358612) 的三个猜想分别涉及末项、阶乘幂和以及删去尾部零和一个 1 后的递推。证明还给出只用乘法与加法的构造、原除法的整除性以及整张表的唯一性。见 [ExtendedStirling](SequenceProofs/ExtendedStirling.lean) 和 [RisingExpansion](SequenceProofs/RisingExpansion.lean)。
- [A379817](https://oeis.org/A379817) 的四个猜想涉及精确分母 $((k+1)!)^2$、方程组系数、全一数行和反向数组。证明包括有理数解的唯一性及分母非零。见 [Interpolation](SequenceProofs/Interpolation.lean) 和 [A379817](SequenceProofs/A379817.lean)。

## 边界条件

A329369 公式 9、10 和 A379817 最后一条共用一个辅助递推。若把原文的 $n>0$ 同时用于奇数行和偶数行，就会遗漏第 1 行。我们采用奇数行在 $n=0$ 也成立的自然解释，因此 $c(1,1)=1$，且 $j>1$ 时 $c(1,j)=0$。

[Boundary.lean](SequenceProofs/Boundary.lean) 还证明了更精确的结论。即使只要求正父行递推，对角线等式以及反向数组等式各自都与这组缺失的初值等价。文件给出了满足受限规则、但不满足对角线等式的具体数组。[SignedBoundary.lean](SequenceProofs/SignedBoundary.lean) 又在整数上验证这一条件，允许行外系数中出现负因子。

A373183 公式 3 与 A329369 公式 8 共用系数 $W$。原文只给了 $k<n$ 的递推，计算 $k=n-1$ 时却会读到较小一行的对角线。参照原文引用的四张欧拉数表，取 $W(0,0,m)=1$，正数行 $W(n,n,m)=0$，其中 $m>0$。[LevelBoundary](SequenceProofs/LevelBoundary.lean) 证明了在其余规则下，此约定与 A373183 公式 3 的整族分段恒等式等价。仅检查所有由一串 1 后接一个 0 构成的二进制串，就已足以确定它。

## 从排列定义读起

取 $n=6=(110)_2$，在四个元素的排列中，两位 1 对应第 1、2 个位置。要求越位位置恰好为这两个位置，共有 7 个排列。只要求越位位置包含在这两个位置中，共有 18 个排列。按实际越位集合分组后，

$$
\mathrm{A284005}(6)=18=1+3+7+7
=\sum_{j\in\{0,2,4,6\}}\mathrm{A329369}(j).
$$

子集对应的四个下标，恰好是 $\binom{6}{j}$ 为奇数的四个下标。一般证明先用[插入最小元的双射](SequenceProofs/Permutations.lean)计算允许越位的排列数，再用 [Lucas 定理和容斥](SequenceProofs/Transform.lean)识别正逆变换。补前导零不影响这个排列数，Lean 中的 `width_independent` 给出了任意允许长度的证明。

## 复现

[GitHub Actions](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml) 会在向 `main` 推送或提交拉取请求时自动构建、核对公理、重放导出证明，并运行四组数值检查。点击一次运行即可查看对应提交的完整日志。

项目固定使用 Lean 4.36.0 和 mathlib v4.36.0。安装带 Lake 的 Lean 工具链和 Git 后，在项目根目录运行以下命令。首次获取依赖需要网络。

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Powerset Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset Mathlib.Combinatorics.Colex Mathlib.Combinatorics.Enumerative.Stirling Mathlib.Data.Fin.Rev Mathlib.Data.Finset.Sort Mathlib.Data.Fintype.Perm Mathlib.Data.List.Permutation Mathlib.Data.Nat.Choose.Lucas Mathlib.Data.Nat.Log Mathlib.Data.Nat.Size Mathlib.GroupTheory.Perm.Fin Mathlib.LinearAlgebra.Matrix.Adjugate Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.LinearAlgebra.Matrix.Determinant.Misc Mathlib.RingTheory.Polynomial.Basic Mathlib.Tactic.Ring
lake build
lake env lean -DwarningAsError=true Audit.lean
```

运行 `python replay.py --all` 可导出全部定理并调用六个检查程序。运行 `python verify.py` 可执行独立数值核对，包括枚举 1 至 10 个元素的所有排列。另用 `python verify_extensions.py` 核对多项式系数、拼接、行形状和 A380971 的两条公式。`python audit_environment.py` 核查编译后的模块和每个定理的公理依赖。两份行列式核验程序 [verify_gram.py](verify_gram.py) 和 [verify_gram_cycles.py](verify_gram_cycles.py) 可各自单独运行，支持 `--quick`。六个 Python 脚本均只使用标准库。Lean 证明不依赖数值脚本。

## 证据和边界

- [验证记录](VERIFICATION.md) 列出了 88 个证明模块、两个汇总入口、835 个定理声明（含 56 个私有辅助引理）和导出检查的范围。只使用 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。
- “猜想”指所引 OEIS 版本中的标注。文献检索无法证明世界范围内尚无证明。本项目不主张首证，也不代表 OEIS 或期刊审稿结论。
- 已有工作包括 Ehrenborg 与 Steingrímsson 的[排列越位集合论文](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf)，尤其是引理 6.1 和定理 6.3。已有的相关形式化、不同题目之间的区别以及出处列于[已有工作](PRIOR_WORK.md)和[英文证明笔记](PROOFS.md#sources-and-scope)。
- 本项目由 OpenAI Codex 辅助完成。题意与代码之间的对应仍值得人工复核。

## 许可与署名

本项目的原创 Lean 代码、Python 检查脚本和工作流采用 [MIT 许可证](LICENSE)。OEIS 条目及其他第三方材料保留各自的署名和许可。OEIS 内容由 OEIS Foundation 依 [CC BY-SA 4.0](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/LICENSE) 提供。出处见[已有工作](PRIOR_WORK.md)和[参考文献](PROOFS.md#sources-and-scope)。
