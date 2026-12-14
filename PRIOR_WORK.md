# 已有工作与查重范围

[首页](README.md) · [拼接与多项式](MIRROR.md) · [A380971](A380971.md) · [验证记录](VERIFICATION.md)

截至 2026 年 12 月 14 日，能确认多项原题早有证明或反例。这里把条目中的猜想标注、公开记录的覆盖范围、本项目 Lean 定理的内容分开列出。**本项目不主张首证。** 有些公式同属一个恒等式，不能按 OEIS 编号或 Lean 定理个数统计成独立发现。

## 本次重点

### A329369 第 10 条与 A379817

- [第 10 条原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A329/A329369.seq#L53-L56) 讨论带标记多项式的非零系数。[A379817 原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A379/A379817.seq#L5-L12) 从有理方程组定义表格。这里核对了分母、矩阵的唯一解、全一数行和反向递推。最后一项和第 10 条都涉及首行约定。见 [Boundary](SequenceProofs/Boundary.lean) 和 [SignedBoundary](SequenceProofs/SignedBoundary.lean)。
- [一份公开 Lean 题面](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/statements/oeis-a379817.lean) 的结论只有 `a n = a n`，[平台说明](https://lefttosolve.com/p/oeis-a379817) 也指出了翻译问题。它没有表达上述四个命题。相邻的 [A379819 已有形式化](https://github.com/ddanila/lefttosolve/blob/14c87e70ba88eca5d463b80a6d2fb060206083b7/problems/a379819/README.md)，使用 A379818 作为输入，行递推也有差别。
- Ehrenborg 与 Steingrímsson 的论文 [The Excedance Set of a Permutation](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf) 中，命题 5.1 讨论在固定字后追加若干相同字母时一列计数的对数凹性。这里的 [RowShape](SequenceProofs/RowShape.lean) 固定输入、改变 A379817 的列号。[TagShape](SequenceProofs/TagShape.lean) 固定一个多项式，比较按幂次排列的非零系数。三个命题的自变量不同。
- [本次推导](MIRROR.md) 包括拼接的加权内积、行的唯一恢复、二阶行列式的下界和最小正值分类、系数乘积分解、固定前缀的最大公约数与总和，以及两组对数凹性和并列峰值结果。在下列检索范围内，未定位到逐项覆盖这些结论的公开证明。经典恒等式、同一数组的别名和不同基底下的表达仍可能给出等价结果。

### A380971 的两条公式

| 文献 | 可确认的内容 | 与本项目的关系 |
|---|---|---|
| [原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380971.seq#L5-L9) 和 [已有反例](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380971.lean) | Robert Joseph 的反例取 $m=1,k=0$，第一条得到 $2=1$。已公开的代码利用第一条否定两条的合取。另见[提交记录](https://github.com/lefttosolve2/open-math-agents/pull/70571)。 | 第一条的反例已有先例。仅反驳合取无法确定第二条的真假。 |
| [A380944 的 Lean 证明](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380944.lean) | 全一数再追加零的 Stirling 数公式。 | 本项目在 [ReferenceStirling](SequenceProofs/ReferenceStirling.lean) 也推导了这个参照项。 |
| [A380179 原文](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380179.seq#L5-L6) 和 [相关证明](https://github.com/lefttosolve2/open-math-agents/blob/87489f76443e9c3ae101f476177a931341b0f53d/proofs/oeis-a380179.lean) | 条目本身的猜想用行和表达 A347420。 | A380971 第二条需要固定列的精确值。这里从原双重和得到递推，再和按二进制权重筛选的和比较。 |

[本项目的两个总定理](SequenceProofs/A380971.lean) 分别证明两条原式成立的充要条件，并证明修正式在各自全域成立。[中文推导](A380971.md) 还列出误差方向和可手算的反例。未找到与这两组完整分类和修正式逐项对应的在先文本。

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

以 [OEIS 固定版本](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7) 为基准，交叉查阅条目链接、MathOverflow、可检索论文和公开 GitHub 记录。对照时检查输入定义、索引起点、量词、符号、空和和边界行。对 A329369 第 2、8、9、10 条及 A379817 四条，暂未确认上述资料中有完全对应的既有证明。若干组成部分有直接先例。

检索可能漏掉未索引、未公开、使用其他记号或没有交叉引用的工作。这里记录的是检索得到的证据。Lean 检查只针对本仓库的形式化命题。本文引用其他项目的源码以核对题面与覆盖范围，未将其计入本仓库的构建或验证结果。
