# 两个端点能赢到哪一格

[离线试算](../ends.html) · [21 页英文稿](../output/pdf/sparse-ends.pdf) · [TeX 源码](sparse-ends.tex) · [Lean 入口](../lean/WordBases/FoldEndsClassification.lean) · [复算说明](REPLICATION.md)

## 先看五格纸带

把一条纸带分成若干个非空的连续段。每段选一格写上段长，其余格写零。两行各做一次，再逐格相加。行的顺序有区别。

```text
上行    2  0 | 3  0  0
下行    0  0  3 | 0  2
合计    2  0  6  0  2
```

中间的 6 来自两个长度为 3 的段。一共用了四段，这种排法给和向量贡献 $z^4$。把同一和向量的所有排法加起来，总权重是 $4z^4+4z^5+z^6$。可在[小规模枚举](../marked.html)中选长度 5 核对。

总段数记为 $H$。给定长度 $n$ 和正实数 $z$，记目标向量 $v$ 的总权重为 $F(v,z)=\sum z^H$，最大值为 $M_n(z)$。当 $z$ 很小时，两段的贡献有明显优势。两行各只用一段，把其中一个标记放在第一格、另一个放在最后一格，得到两端向量 $E_n=(n,0,\ldots,0,n)$。交换两行仍得到它。剩下的问题是这个优势能保持多久。

## 加一格会怎样

格号从零开始。在 $0,i,n-1$ 三处依次写 $i,n+1,j$，其余为零，称为 $C_{i,j}$。这里 $i,j\ge1$ 且 $i+j=n-1$。五格例子是 $C_{2,2}$。翻转纸带得到 $C_{j,i}$。

| 权重 | 长度 | 全部最优向量 |
|---|---:|---|
| $1/1000$ | 5,457,795 | 只有两端 |
| $1/1000$ | 5,457,796 | $C_{2728897,2728898}$ 和它的镜像 |
| $1/1231$ | 8,272,322 | 只有两端 |
| $1/1231$ | 8,272,323 | 两端与 $C_{4136161,4136161}$ 并列 |
| $1/1231$ | 8,272,324 | $C_{4136161,4136162}$ 和它的镜像 |

[Lean 算例](../lean/WordBases/FoldEndsExamples.lean)与[精确并列](../lean/WordBases/FoldEndsOdd.lean)给出其中的关键等式。[20 组整数记录](../evidence/sparse-ends.csv)还列出了前一格、最后一格、下一格的差值，超长数字应按整数或文本读入。

## 只比两个数就够的范围

令 $t=z^2$，$i=\lfloor(n-1)/2\rfloor$，$j=\lfloor n/2\rfloor$，再令

$$
S=2+(n-1)t,\qquad R_k=2z+(k-1)t,\qquad P=R_iR_j.
$$

[两端的权重](../lean/WordBases/FoldEndsPositions.lean)是 $tS$。[中央三点的权重](../lean/WordBases/FoldEndsTriple.lean)是 $tP$。固定两头的距离，两个因子越平衡，乘积越大。

若 $n\ge3$，$0<z\le1/512$ 且 $(n-1)t\le11/2$，则 [Lean 中的完整分类](../lean/WordBases/FoldEndsWindow.lean)给出

$$
M_n(z)=t\max(S,P).
$$

- $S>P$ 时只有两端最优。
- $S<P$ 时只有中央三点及其镜像最优。奇数长度时这两个向量相同。
- $S=P$ 时两类都最优。奇数长度有两个解，偶数长度有三个。

证明的主要工作是排除其余向量。对恰有三个正项的向量，[中间一步](../lean/WordBases/FoldEndsFirstThree.lean)把两行同时走的贡献与只走一行的贡献分开算。对四个或更多正项，[后缀估计](../lean/WordBases/FoldEndsMany.lean)同时控制整条对角线之和、经过指定格的部分和、单一状态的贡献。这样就能统一处理正项数随纸带增长的情形。英文稿第 8 至 13 页给出这两段推导。

**超出上述长度范围时**，仍可对所有 $0<z\le1/512$、$n\ge3$ 判断两端是否最优。[全长判据](../lean/WordBases/FoldEndsCriterion.lean)为 $P\le S$，其中严格小于等价于独占。若 $(n-1)t>11/2$，三点已强于两端，这个比较没有给出该范围内的全部最优向量。

对任意 $z>0$、$n\ge2$，两端在至多两个正项的向量中独占。若 $((n-1)t)^2+8t<4$，它还在全部向量中独占。这个[充分条件](../lean/WordBases/FoldEndsPeak.lean)不需要 $1/512$ 限制。

## 求出最后长度

固定 $0<z\le1/512$。令 $c=(1-z)^2$，$D=(c+\sqrt{1+2c})/t$，$k=\lfloor D\rfloor$。两个候选量的差可以写成

$$
P-S=(it-c)(jt-c)-(1+2c).
$$

奇数长度 $2d+1$ 时只需判断 $d\le D$。一旦两端严格落败，增加一格会使差继续变大。因此[最后最优长度](../lean/WordBases/FoldEndsCutoff.lean) $L$ 只能是 $2k+1$ 或 $2k+2$。若 $(kt-c)((k+1)t-c)\le1+2c$，就取后者。更早的长度 $n\ge2$ 一律独占。

[带余项的估计](../lean/WordBases/FoldEndsExpansion.lean)给出

$$
L=\frac{2+2\sqrt3}{z^2}-\frac{4+4/\sqrt3}{z}+R,\qquad 1<R<14/3.
$$

反过来，[固定任意整数长度](../lean/WordBases/FoldEndsTransition.lean) $n\ge1\,429\,155$，都有唯一临界权重 $z_n\in(0,1/512)$。在所有正实权重中，低于它时两端独占，等于它时按上表规则并列，高于它时两端严格落败。$z_n$ 随 $n$ 严格减小。这里没有声称起始长度最佳。

## 并列能否刚好落在分数上

在小权重范围内，若两端在 $n\ge3$ 与对手并列，且权重是最简正分数 $a/m$，清分母后得到 $a^2\mid 2m^4$，所以 $a=1$。

对奇数长度 $n=2d+1$，取 $d=(m-1)^2+mu$，整数方程化成 $u^2+4m=3m^2+2$。从 $(1231,2131)$ 开始不断应用

$$
(m,u)\longmapsto(7m+4u-4,12m+7u-8)
$$

就得到全部这样的并列权重 $1/m$。逆变换会严格减小分母，直到小于 512。这给出了[穷尽性证明](../lean/WordBases/FoldEndsOdd.lean)。在读本下方可以逐项试算。

对偶数长度 $n=2d+2$，在 $m\ge512$、$d\ge1$ 时，[等价条件](../lean/WordBases/FoldEndsClassification.lean)为

$$
(2m+d-1)(2m+d)=m^2(2m^2+2d+1).
$$

这要求 $m$ 为偶数。扫描至 $10^6$ 没有命中。这个有限结果不能排除更大的分母。

## 本地复算

在 `word-bases` 目录运行以下命令。前四条只需 Python 标准库。最后一条需要 Node、Playwright 和 Chromium 或设置了 `BROWSER_BIN` 的 Chrome。

```sh
python -B checks/sparse_ends.py
python -B checks/sparse_ends.py --weight 1/1000 --length 5457796
python -B checks/sparse_ends.py --weight 1/1231 --length 8272323
python -B checks/sparse_ends.py --length 1429155
node checks/test_ends.cjs
```

[Python 程序](../checks/sparse_ends.py)直接枚举长度 2 至 8 的 1,140,573 对排法，核对 145,077 个目标。对 1,799 个有理输入，整数开方与按长度二分得到相同的截止值。另有 64 项并列和逐分母扫描，见[复算日志](../evidence/sparse-ends.log)。[浏览器测试](../checks/test_ends.cjs)独立使用未配方的整数多项式检验页面结果，见[离线记录](../evidence/ends-browser.json)。

[论文](../output/pdf/sparse-ends.pdf)第 20 页列出了定理与 Lean 文件的对应关系。48 个 `FoldEnds` 文件中的 228 条具名结果逐一进入[类型及公理检查](../lean/Audit.lean)。Python 和浏览器用于复核实例，Lean 证明不依赖这些运行输出。这里的极值针对两行分段之和，不能直接当作完整行列式问题的增长率。匿名稿说明了 AI 辅助范围，未主张首创性或通过同行评审。
