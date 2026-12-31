# 哪些长度会提前换位？

[打开离线读本](../frequency.html) · [24 页匿名审阅稿](../output/pdf/early-frequency.pdf) · [Lean 主定理](../lean/WordBases/FoldFrequencyTheorem.lean) · [整数程序](../checks/early_frequency.py) · [英文复现步骤](REPLICATION.md)

## 从相差一格的两条纸带说起

取两条等长的纸带，每条切成若干非空段。在每段挑一格写上段长，余下格子写零。两行对应相加，得到一个向量。总段数为 $H$ 的有序排法给向量贡献 $z^H$。把产生同一向量的所有贡献相加，得分最高的向量就叫赢家。

增加权重 $z$ 时，赢家会从三个非零位置变为四个。把这一分界记作 $\tau_m$，其中 $m$ 是纸带长度。极限估计给出的分界是 $s_m=\sqrt{27/(4(m-1))}$。[上一篇](gap-switches.md)证明了从 $m=675\,000\,001$ 起，$\tau_m<s_m$。两端各有一个四格赢家。它的四个位置为 $0,g,m-1-g,m-1$，相应数值为 $g,m-g,m-g,g$。

真实分界和预测分界之间，外间距 $g$ 要么保持不变，要么增加一次。我们把后者叫**提前换位**，用 $I_m=1$ 表示。累计数 $C(n)$ 统计 $675\,000\,001\le m\le n$ 中有多少个长度满足 $I_m=1$。统计对象是长度，每个长度最多贡献一。

| 长度 $n$ | 此处是否提前换位 | 累计数 $C(n)$ |
|---:|:---:|---:|
| 675,023,748 | 否 | 0 |
| 675,023,749 | 是 | 1 |
| 675,054,001 | 是 | 10,085 |
| 675,063,748 | 是 | 13,334 |
| 675,091,253 | 是 | 13,335 |
| 1,000,000,000,000 | 否 | 197,397,852,656 |
| 1,000,000,000,001 | 是 | 197,397,852,657 |

在[读本](../frequency.html)中点“第 10¹² 次”，会直接得到长度 5,063,170,598,826。点“本组最低点”，再加一格，就能从本组的第一次提前换位开始看。切换到“按长度”可输入普通整数或 $10$ 的幂。除了图形定位，计算都使用整数。读本中比例和 $Y$ 向下截取六位小数。

## 一个标签对应一组

[整数判据](../lean/WordBases/FoldOrbitBlocks.lean)说，发生提前换位当且仅当存在非负整数 $d$ 使

$$
m\equiv d\pmod 3,\qquad 27d^2-89d+31<16m\le 27d^2-57d+17 .
$$

写成 $m=d+3j$，就得到 $A_d<j\le B_d$，其中

$$
A_d=\lfloor(27d^2-105d+31)/48\rfloor,\qquad
B_d=\lfloor(27d^2-73d+17)/48\rfloor .
$$

适用长度从 $d=20002$ 开始。每组都是步长为三的等差数列，组间互不重叠。第一组有 13,334 项，从 675,023,749 到 675,063,748。下一项跳到 675,091,253。[分组证明](../lean/WordBases/FoldFrequencyBlocks.lean)给出起点和顺序。

## 一次整数平方根就能计数

令 $H_0=20001^2=400\,040\,001$。每组的大小 $L_d=B_d-A_d$ 满足

$$
3L_d=2d-1+E(d)-E(d-1).
$$

这里 $E$ 以 48 为周期。按 $d\bmod48$ 查下表，每行从左侧标出的余数开始。Lean 的 [correction](../lean/WordBases/FoldFrequencyResidue.lean) 存储 $E+3$，以便用自然数运算。

| 起始余数 | +0 | +1 | +2 | +3 | +4 | +5 | +6 | +7 | +8 | +9 | +10 | +11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | −1 | −1 | −3 | −1 | −1 | 0 | 2 | 2 | 3 | 2 | 2 |
| 12 | 3 | 2 | 2 | 3 | 5 | 5 | 6 | 5 | 5 | 6 | 8 | 8 |
| 24 | 6 | 5 | 5 | 6 | 5 | 5 | 3 | 2 | 2 | 0 | −1 | −1 |
| 36 | 0 | 2 | 2 | 3 | 2 | 2 | 0 | 2 | 2 | 0 | −1 | −1 |

把各组相加时，中间的修正项正好相消。记 $P(k)=(k^2+E(k)-H_0)/3$，它给出从标签 20002 到 $k$ 的完整组总数。对 $n\ge675\,000\,001$，令

$$
k=\lfloor(57+\sqrt{1728n+1305})/54\rfloor,\qquad d=k+1 .
$$

加上当前这组已经出现的项，就有[精确公式](../lean/WordBases/FoldFrequencyExact.lean)

$$
C(n)=P(k)+\max(0,\lfloor(n-d)/3\rfloor-A_d).
$$

反向查询第 $r$ 个提前换位的长度时，要求 $r\ge1$。令 $T=3r+H_0$，$h=\lfloor\sqrt T\rfloor$。若 $h^2+E(h)\ge T$ 取 $d=h$，否则取 $d=h+1$。答案是

$$
m_r=d+3(A_d+r-P(d-1)).
$$

[定位证明](../lean/WordBases/FoldFrequencyLocate.lean)用模三同余排除第三个候选，[反查证明](../lean/WordBases/FoldFrequencySelect.lean)给出 $m_r\le n\iff r\le C(n)$。两种查询都只用一次整数平方根和固定次数的整数运算。大整数的位数仍会影响运行时间。

## 自然密度与波动

提前换位的[自然密度](../lean/WordBases/FoldFrequencyDensity.lean)是 $16/81$，约为 19.7531%。记 $S(n)=n-675\,000\,000$，则

$$
-20d\le81C(n)-16S(n)\le58d.
$$

图中纵轴采用中心化误差 $\Delta$，页面上方还给出它的归一化值 $Y$。

$$
\Delta(n)=81C(n)-16n+10\,801\,080\,027,\qquad
\rho(n)=4\sqrt{n/27},\qquad Y(n)=\Delta(n)/\rho(n).
$$

每次提前换位使 $\Delta$ 增加 65，未换位时减少 16。每个标签划出的整数区间里，$\Delta$ 在首项前一格达到唯一最小值，在末项达到唯一最大值。读本的大图连起端点与极值，下方的小格显示逐步变化。由[精确极值](../lean/WordBases/FoldFrequencyExtrema.lean)和[等号族](../lean/WordBases/FoldFrequencySharp.lean)可知

$$
35d-74\le\Delta(n)\le57d+244 .
$$

上下两侧都能无限次取等号。$\Delta$ 和直接用适用长度数居中的 $81C-16S$ 相差 1,080,027。固定常数除以 $\rho(n)$ 后趋于零，小样本里不能忽略。

## 只看其中一类也得到同一条分布

从所有适用长度中等概率取一个，$Y$ 的极限分布在 $[35,57]$ 上均匀。只看提前换位的长度，或者只看没有提前换位的长度，也都趋于同一个均匀分布。给定 $0\le x\le1$，阈值取 $35+22x$。从 $n\ge2\,025\,000\,000$ 起，截至 $n$ 的三种样本中，低于或等于阈值的比例与 $x$ 相差至多

| 样本 | 误差上界 |
|---|---:|
| 全部适用长度 | $152/\rho(n)$ |
| 提前换位 | $160/\rho(n)$ |
| 未提前换位 | $184/\rho(n)$ |

见[全体](../lean/WordBases/FoldFrequencyUniform.lean)、[条件分布](../lean/WordBases/FoldFrequencyConditional.lean)及[联合极限](../lean/WordBases/FoldFrequencyTheorem.lean)。这里的独立性是极限下单个长度的状态和归一化偏差之间的关系。相邻两个长度不能同时提前换位。更细地，[每个目标值](../lean/WordBases/FoldFrequencyCluster.lean)都能由前者不换位、后者换位的一对相邻长度同时逼近。

[阈值表](../evidence/early-distribution.csv)使用截至 $10^9$ 的 325,000,000 个适用长度。此时 $Y\le35$ 的有 182 个，$Y>57$ 的仍有 76,360 个。表中包括精确分子与分母，读本用它展示有限样本和极限的差异。

## 怎样复核

在解压后的目录下运行以下命令。程序只用 Python 标准库，默认对照两张证据表。分布查询按组逐段检验，用整数平方比较阈值。

```sh
python -B checks/early_frequency.py
python -B checks/early_frequency.py --upto 1000000000000
python -B checks/early_frequency.py --nth 1000000000000
python -B checks/early_frequency.py --range 675023749 675063748
python -B checks/early_frequency.py --cell 20002
python -B checks/early_frequency.py --distribution 1000000000 1/2
```

读本长度输入上限为 $10^{200}$，反查序号上限为 $10^{198}$，程序的分布查询上限为 $10^{10}$。这些限制用于控制交互计算量。定理对所有适用长度、所有正整数序号成立。[24 行长度表](../evidence/early-frequency.csv) · [计算记录](../evidence/early-frequency.log) · [专门例子的 Lean 核验](../lean/WordBases/FoldFrequencyExamples.lean)。

英文稿披露了 AI 辅助范围。这里没有声称首创。第 20 页另一种归一化的分布说明和第 22 页数值查找的实现说明是纸面补充论证。
