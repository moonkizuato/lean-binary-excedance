# 换位提前了多少？

[离线读本](../motion.html) · [20 页英文审阅稿](../output/pdf/transition-shift.pdf) · [Lean 入口](../lean/WordBases/FoldShiftedTheorem.lean) · [整数复算](../checks/transition_shift.py) · [复现指南](REPLICATION.md)

两条长为 $n$ 的纸带各自分成非空的连续段。每段选一格写下段长，其余格填零。把两行对应位置的数相加，得到一个向量。相同向量可以来自许多种有序排法，若两行共有 $H$ 段，这种排法就贡献 $z^H$。把同一向量的贡献加起来，得到它的总权重。我们问，哪个向量的总权重最大？

把非零格数减一称为级数。让 $z$ 从零右侧逐渐增大，第 $r$ 次换位指最优格数从 $r+1$ 变为 $r+2$。上一篇[非零格数稿](support-switches.md)证明，给定任意固定的 $K$，所有充分长的纸带都能依次看到前 $K$ 次换位。短纸带可能跳级。

## 一个能用分数核对的例子

在读本中选“有理并列”。当 $n=8\,272\,323$，第一次分界恰好在 $1/1231$。选择“真实换位”，两格和三格都能取到最大值。选择“旧预测值”，只有三格能赢。选择“修正值”，两格独占。放大余项后，从左往右拖动滑块，就能看到这次换位。

设 $N=n-1$，$\tau_{n,r}$ 是换位点，记

$$
\gamma_1=2+2\sqrt3,\qquad
\gamma_r=\frac{(r+1)^{r+1}}{r^r}\quad(r\ge2),\qquad
s=\sqrt{\gamma_r/N}.
$$

旧预测值 $s$ 来自两个极限分支的交点。实际的换位点比它早多少？[误差定理](../lean/WordBases/FoldShiftedRate.lean)给出

$$
\tau_{n,r}=s-\frac{a_r}{N}+O_r(N^{-3/2}),\qquad
a_1=2+\frac{2}{\sqrt3},\qquad a_r=2\quad(r\ge2).
$$

每个固定级数都有自己的误差上界。这里没有让 $r$ 随 $n$ 一起增大。把提前量乘以 $N$ 得到 $\Delta=N(s-\tau_{n,r})$，那么 $\Delta\to a_r$。

- **在旧预测值处谁赢？** 对固定级数，所有充分大的长度都只有 $r+2$ 个非零格的向量能赢。更一般地试取 $z=s-\lambda/N$。任意固定的 $\lambda>a_r$ 最终选出 $r+1$ 格，$\lambda<a_r$ 最终选出 $r+2$ 格。[统一判别](../lean/WordBases/FoldShiftedChoice.lean)还允许在有界范围内变化，只需与 $a_r$ 保持给定正距离。
- **第一次换位的余项有多大？** 对 $n\ge1\,429\,155$，[严格夹界](../lean/WordBases/FoldShiftedSharp.lean)为 $s<a_1-\Delta<4s$。因此修正值 $p=s-a_1/N$ 位于真实换位点左侧，误差恰是 $N^{-3/2}$ 量级。[临界取值](../lean/WordBases/FoldShiftedCritical.lean)仍由两端向量独占。英文稿第 15 页从有限不等式进一步推得 $(a_1-\Delta)/s\to4/3+4\sqrt3/9$。这一极限推导保留在纸面，当前正式代码证明了严格夹界。
- **第二次有具体长度吗？** 对所有 $n\ge7\cdot10^{26}+1$，[第二次提前量](../lean/WordBases/FoldShiftedFour.lean)满足 $\Delta>2-350s$，且在 $s$ 处最优向量恰有四格非零。对 $n\ge7\cdot10^{150}+1$，[双侧估计](../lean/WordBases/FoldShiftedSeven.lean)给出 $|\Delta-2|<10^{-60}$。这些都是充分条件。

## 为什么每次都提前

令 $t=z^2$，$X=Nt$。前一篇的极限模型里，端点分支为 $2+X$，从第二级开始，各分支为 $(X/r)^r$。这次保留端点分支，把所有幂分支的自变量统一换成 $X+4z$。[一致估计](../lean/WordBases/FoldShiftedUniform.lean)证明，若 $nz^2$ 有给定上界 $B$ 且 $z$ 满足稿件第 3 页的小量条件，则

$$
\left|\frac{M_n(z)}{z^2}-\max\left(2+X,\ \max_{r\ge2}\left(\frac{X+4z}{r}\right)^r\right)\right|
\le C_B z^2 .
$$

这里 $M_n(z)$ 是最大总权重。它与分支最大值的差是在除过 $z^2$ 以后估计的。

下界的想法可以直接数。取正间距 $d,k,\ldots,k$，总和为 $N$。在两个边界分别有两种单行选择，贡献 $2z$，双行选择分别贡献 $(d-1)t$ 和 $(k-1)t$。只数内部格都由两行同时写入的排法，归一化贡献已经达到

$$
(2z+(d-1)t)(2z+(k-1)t)(kt)^{r-2}.
$$

取 $k=\lfloor N/r\rfloor+1$，用第一段吸收余数。[整数构造](../lean/WordBases/FoldShiftedWitness.lean)和[取整估计](../lean/WordBases/FoldShiftedRounding.lean)说明误差只有二阶。这里数的是一部分排法。长度 3 至 8 的 120 组正间距中，只有 21 组恰好达到所数的贡献。

上界的难点在内部的单行选择。若相邻两次写入都动用两行，间距为 $g$ 时两行端点的可选状态至多 $g$ 个。若只剩 $m$ 个，就损失了 $g-m$ 个位置。[计数引理](../lean/WordBases/FoldShiftedEdges.lean)把一次孤立的单行选择数压在相邻两段损失之和的四倍以内。连续两次单行选择本身就带有 $z^2$。[后缀递推](../lean/WordBases/FoldShiftedSuffix.lean)保留一部分损失给前一段使用，最终只有左右边界各留下一个 $2z$。第一次换位与端点分支相交，后续都是两个幂分支相交，这正是第一次系数不同的原因。

## 复核路径

从本项目目录运行以下命令。

```text
python -B checks/transition_shift.py
python -B checks/transition_shift.py --first 8272323
python -B checks/transition_shift.py --rank 2 --places 60
node checks/test_motion.cjs
```

[首次分界表](../evidence/shift-first.csv)给出 12 个长度的有理区间。两列分子都除以 $10^{\text{grid\_power}}$。用端点比较式直接代入两个分数即可复核符号。即使已知某个根是有理数，它也未必落在十进制格点上。

[后续界表](../evidence/shift-powers.csv)覆盖 $2\le r\le32$ 的四种精度。列名里的 $d$ 表示目标是 $|\Delta-2|<10^{-d}$，表内指数 $L$ 表示 $n\ge 2^L+1$ 即可。英文稿第 18 页列出了检验条件。计算程序检查每个指数和它的前一个指数。前一指数未满足这组充分条件，不能推出那里没有换位。

[数值记录](../evidence/transition-shift.log)还包含 527 组取整构造、8,294 组相邻切口和独立枚举。[浏览器记录](../evidence/motion-browser.json)检查本地打开时的输入、区间、表格、链接和页面宽度。在很短的适用区间内，若首次换位后的试取权重超过 $1/512$，页面保守显示“至少三格”。没有额外假设所有赢家对应同一向量。

匿名稿文末说明 AI 在猜想、证明、形式化、计算和撰写中的参与范围。此处的验证不确定历史优先权，也不能替代同行评审。
