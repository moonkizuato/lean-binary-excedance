# 已有工作与查重范围

[首页](README.md) · [拼接与多项式](MIRROR.md) · [A380971](A380971.md) · [验证记录](VERIFICATION.md)

2026 年 12 月 15 日的查重记录已确认多项原题早有证明或反例。12 月 16 日补充了行列式的相关文献。这里把条目中的猜想标注、公开记录的覆盖范围、本项目 Lean 定理的内容分开列出。**本项目不主张首证。** 有些公式同属一个恒等式，不能按 OEIS 编号或 Lean 定理个数统计成独立发现。

## 固定最大权的行列式

[早期代码](https://github.com/moonkizuato/lean-binary-excedance/tree/5c44804e3203855cf0f01bb72b48717475162672)已证明拼接配对、普通行的归一化恢复、二阶行列式的阶乘下界与全局最小值。[Sharp](SHARP.md) 进一步固定词族大小和实际最大权，在任意长度的规范词族中求精确最小正值，并给出两种参数范围的取等条件。这里没有把一般极值问题归给某条 OEIS 猜想。

- 全一词对应的块计数和矩阵分解有明确先例。参见 [Clark 与 Ehrenborg 的越位矩阵工作](https://doi.org/10.1016/j.ejc.2008.11.014)、[Bényi 与 Hajnal 的定理 12(ii)](https://arxiv.org/pdf/1602.08684#page=11)、[Kaneko 等的式 (2.9)](https://arxiv.org/pdf/1604.00622#page=6) 和 [Knuth 第 29 页的行列式记载](https://cs.stanford.edu/~knuth/papers/poly-Bernoulli.pdf#page=29)。这类特定方阵的求值与在所有词族中取极小是两个不同的问题。
- [Lecras 的引理 5](https://oeis.org/A373183/a373183.pdf#page=2)给出普通幂系数的正支撑，结合 [He 的式 (7) 和 (11)](https://doi.org/10.5281/zenodo.25120614) 换到下降阶乘基，即可得到全一词行相对于最高坐标的逐项最小性。He 的式 (9) 使用追加 1 再追加若干零的观测。[这里的一般正权恢复](Sharp/Probes.lean)用直接追加零的归一化观测。
- 分裂估计也可由 [Sibuya 第 698 页式 (3.2)](https://www.ism.ac.jp/editsec/aism/pdf/040_4_0693.pdf#page=6) 推出。整数对角化可与 [Miller 和 Stanton 定理 8](https://arxiv.org/pdf/1704.03539#page=15) 的首一基矩阵比较。论证重点是[同一个非零子式强制给出的一组下界](Sharp/Forced.lean)、[尾和代价](Sharp/Cost.lean)及[取等条件](Sharp/Equality.lean)。

## 本次重点

### A329369 第 8 至 10 条与 A379817

Zixuan He 的预印本 [Binary operator refinements for prescribed excedance sets](https://doi.org/10.5281/zenodo.25120614)（2026 年 12 月 12 日）已给出以下证明。对照编号以原条目和该文的边界约定为准。

| 条目 | 预印本中的位置 | 边界及覆盖范围 |
|---|---|---|
| A329369 第 10 条 | 定理 2.1，式 (5) 至 (7) | 规定 $B(1,1)=1$，证明幂次位置、非零系数递推及系数和。 |
| A329369 第 9 条及 A379817 四条 | 定理 3.1，式 (9) 至 (11) 及其推论 | $m=0$ 给出对角线。一般情形给出带符号 Stirling 修正、插值唯一性、分母、全一数行及反向数组。 |
| A329369 第 8 条 | 定理 4.1，式 (12) 至 (13) | 取 $n>0$，使用 $W(0,0,r)=1$ 和正数行对角线为零的约定。 |

本项目给出相应的 Lean 证明。先前版本遗漏了上述预印本。

- [第 10 条原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A329/A329369.seq#L53-L56) 讨论带标记多项式的非零系数。[A379817 原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A379/A379817.seq#L5-L12) 从有理方程组定义表格。这里核对了分母、矩阵的唯一解、全一数行和反向递推。最后一项和第 10 条都涉及首行约定。见 [Boundary](SequenceProofs/Boundary.lean) 和 [SignedBoundary](SequenceProofs/SignedBoundary.lean)。
- [一份公开 Lean 题面](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/statements/oeis-a379817.lean) 的结论只有 `a n = a n`，[平台说明](https://lefttosolve.com/p/oeis-a379817) 也指出了翻译问题。它没有表达上述四个命题。相邻的 [A379819 已有形式化](https://github.com/ddanila/lefttosolve/blob/14c87e70ba88eca5d463b80a6d2fb060206083b7/problems/a379819/README.md)，使用 A379818 作为输入，行递推也有差别。
- Ehrenborg 与 Steingrímsson 的论文 [The Excedance Set of a Permutation](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) 中，命题 5.1 讨论在固定字后追加若干相同字母时一列计数的对数凹性。这里的 [RowShape](SequenceProofs/RowShape.lean) 固定输入、改变 A379817 的列号。[TagShape](SequenceProofs/TagShape.lean) 固定一个多项式，比较按幂次排列的非零系数。三个命题的自变量不同。
- [拼接恒等式](MIRROR.md#拼接恒等式)的矩阵已有先例。Corteel、Josuat-Vergès、Prellberg 与 Rubey 的[命题 2](https://arxiv.org/pdf/0811.4606#page=4)取 $q=1$，再把行向量第 $i$ 个坐标除以 $i!$，就得到本项目的两种更新。加权配对来自它们的伴随关系。
- [推导笔记](MIRROR.md)还给出归一化行的恢复、二阶行列式的下界和最小正值分类、系数乘积分解、固定前缀的最大公约数与总和，以及对数凹性和并列峰值。是否能从早期结果推出这些命题，需要逐项判断。

### A380971 的两条公式

| 文献 | 可确认的内容 | 与本项目的关系 |
|---|---|---|
| [原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380971.seq#L5-L9) 和 [已有反例](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380971.lean) | Robert Joseph 的反例取 $m=1,k=0$，第一条得到 $2=1$。已公开的代码利用第一条否定两条的合取。另见[提交记录](https://github.com/lefttosolve2/open-math-agents/pull/70571)。 | 第一条的反例已有先例。仅反驳合取无法确定第二条的真假。 |
| Olivier Roland 与 Codex 的[预印本](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/kurkov-en.pdf)及 [PR #63066](https://github.com/lefttosolve2/open-math-agents/pull/63066)（2026 年 11 月 29 日） | 第 1 页给出两条原式的反例，参数分别为 $(m,k)=(1,2)$ 和 $(n,k)=(2,0)$。式 (1) 和 (2) 的证明见第 2 至 3 页。式 (2) 可去掉筛选，也可保留权重至少为 $k+1$ 的项。 | [配套 Lean 文件](https://github.com/IntelligentRebel/open-math-agents/blob/d74e56cee621817102b890039feda21848285d71/publications/roland-codex/A380971.lean#L78-L91)分别反驳两条原式。两条通用修正式已有文字证明，本项目用 Lean 证明了通用修正式、原式的成立范围和范围外的误差方向。 |
| [A380944 的 Lean 证明](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380944.lean) | 全一数再追加零的 Stirling 数公式。另见 VestigeClub 的 [PR #44962](https://github.com/lefttosolve2/open-math-agents/pull/44962) 和[证明源码](https://github.com/lefttosolve2/open-math-agents/blob/187591e6a27f7ebf2a8bde88316522c5466129e4/proofs/oeis-a380944.lean)。 | 本项目在 [ReferenceStirling](SequenceProofs/ReferenceStirling.lean) 也推导了这个参照项。 |
| [A380179 原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380179.seq#L5-L6) 和 [相关证明](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380179.lean) | 条目本身的猜想用行和表达 A347420。 | A380971 第二条需要固定列的精确值。这里从原双重和得到递推，再和按二进制权重筛选的和比较。 |

[本项目的两个总定理](SequenceProofs/A380971.lean) 分别证明两条原式成立的充要条件，并证明修正式在各自全域成立。[中文推导](A380971.md) 还列出误差方向和可手算的反例。上述预印本证明了修正式。原式的全参数分类及严格偏差是另外的命题，不能从一个反例得出。

## 已有直接证明或反例

| 原问题 | 先前公开记录 | 本项目的处理 |
|---|---|---|
| MathOverflow [434911](https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1)，即 A329369 第 5 条 | xinjieyua 的[文字证明](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/mathoverflow-434911.pdf)覆盖原题的 $m,n,p$ 并给出 Newton 展开。另见[笔记与检验程序](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/README.md)。 | [原式与化简](MO434911.md)从题目递推开始，系数写成第二类 Stirling 数与二项式系数的差。化简式包含 $p=0,n-1$。 |
| [A373183 第 1 至 9 条](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A373/A373183.seq#L9-L26) | NOELOO6 的[九条对照](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/solutions/A373183.md)及[代码](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A373183.lean)均有对应处理。第 5 条已有[同一反例及分段修正](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A373183.lean#L425-L488)和[另一份文字推导](https://github.com/xinjieyua/dyadic-sequence-notes/blob/3f2c639ab2e6dda2bae07336d54c1234042a96f3/oeis-a373183-conjecture-5.pdf)。 | [Classification](SequenceProofs/Classification.lean) 在后缀不进位时给出原式成立的充要条件。另见 [LevelBoundary](SequenceProofs/LevelBoundary.lean) 的对角线条件。 |
| A329369 第 1、3、4、7 条及相关变换 | 经典论文的引理 6.1、6.2、定理 6.3 和命题 6.5 给出相关计数方法和特例。另有 [A357990 第一列](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A357990.lean#L109)、[第 4 条](https://github.com/the-omega-institute/trureturing/blob/2efa05f0eecfdd100df6433dfece2135a58d9f6d/D5/S3/Combinatorics/Permutation/KurkovA329369ConjectureFour.lean#L366-L376)及 [A358612 三条公式](https://github.com/NOELOO6/lean-conjecture-proofs/blob/b5c53429cebebd7a726abf4e01ecff34f1fd3a23/Conjectures/A358612.lean) 的 Lean 代码。 | 通过实际排列、二项式奇偶性、阶乘基和整数递推建立联系。第 4 条和 A358612 的求和式重合。 |
| A329369 第 6 条和 A373183 第 2 条 | Julien Lecras 的[原始附件](https://oeis.org/A373183/a373183_5.txt)第 423、468 行附近给出 $(n,m,q)=(2,0,1)$ 的反例及 $0\le q<2^m$ 的限定条件。 | [BitRecurrence](SequenceProofs/BitRecurrence.lean) 证明限定后的版本，保留无限制版本的反例。 |

Haobo Ma 与 Wenlin Zhang 的[覆盖表](https://github.com/mathesis-papers/10.5281-zenodo.24446051-kurkov-s-binary-stirling-row-edge-and-extensions-of-ehrenborg-steingrimsson/blob/868e40121a9a567addeb239f0bbfcb2ccf50bbe4/manuscript/note.tex#L536-L560)也逐项讨论了二项式变换、扩展 Stirling 数、行多项式、后缀限制和欧拉数。见[论文存档](https://doi.org/10.5281/zenodo.24446052)。表中明确列出的未涉及问题仅说明该文的范围。

434911 的[另一份题面](https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/statements/mo-434911.lean)只检查有限多个全一串，缺少参数 $p$。上表已列出覆盖完整原题的文字证明。查重时要区分这两份记录。

## 检索与判断方法

以 [OEIS 固定版本](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7) 为基准，交叉查阅条目链接、MathOverflow、可检索论文和公开 GitHub 记录。对照时检查输入定义、索引起点、量词、符号、空和和边界行。对 A329369 第 2 条，暂未在上述资料中确认完全对应的既有证明。第 8 至 10 条与 A379817 四条的在先证明已列于上文。

检索可能漏掉未索引、未公开、使用其他记号或没有交叉引用的工作。这里记录的是检索得到的证据。Lean 检查只针对本仓库的形式化命题。本文引用其他项目的源码以核对题面与覆盖范围，未将其计入本仓库的构建或验证结果。
