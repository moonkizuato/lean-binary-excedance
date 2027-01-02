# 二进制越位词的幺模基

本目录收录 22 篇匿名审阅稿、17 个离线读本和一个可单独构建的 Lean 项目。若从 GitHub 获取，请下载并解压整个项目，再打开本目录中的 HTML。读本的计算可独立运行，文献和证据链接需要保留目录结构。

双击 [交互读本](index.html) 可以按权重构造词族、替换单行、查词族和验行列式，页面无需安装或联网。[61 页英文稿](output/pdf/word-bases.pdf) 给出定理、证明、计算依据和 AI 辅助范围。[English replication guide](notes/REPLICATION.md) 列出复现步骤。

For a guided tour in English, see the [replication guide](notes/REPLICATION.md). The [first-arrival classification](output/pdf/first-arrivals.pdf) explains the model. For the growth question, start with [displaced reflection](output/pdf/displaced-reflection.pdf). The analytic upper bounds in [concentration](output/pdf/pascal-concentration.pdf) remain on paper. These drafts do not claim historical priority.

## 三点例外的次数，能用一条曲线猜中多少？

[离线试算](predict.html) · [中文说明](notes/count-prediction.md) · [36 页匿名英文稿](output/pdf/count-prediction.pdf) · [长度表](evidence/predict-lengths.csv) · [常数修正表](evidence/predict-shifts.csv) · [阈值表](evidence/predict-cuts.csv) · [周期表](evidence/predict-periods.csv)

从长度 675,000,001 开始，每次第二次换位出现三个网格点，就给累计次数加一。把 $31\sqrt{27(n-1)}/27-155000$ 加 1 再取到最近整数，长期能猜中 **40/93**。所有最优常数恰好组成闭区间 $[17/18,19/18]$。即使允许修正量单调变化，也不能在极限上超过这个比例。见[主定理](lean/WordBases/FoldMixtureTheorem.lean)与[误差分布](lean/WordBases/FoldMixtureUniform.lean)。

若事先知道全部次数，想让每步都拟合正确且修正量的总变差最小，可以在半整数处查一张 62 格方向表。长度 **675,580,128** 首次排除全部更短的周期。只少看一个长度，46 格就够了。见[最小代价](lean/WordBases/FoldMixtureMinimum.lean)、[周期条件](lean/WordBases/FoldMixturePeriods.lean)与[精确截止点](lean/WordBases/FoldMixtureDeadline.lean)。

## 为什么恰好有两个网格点？

[离线查询](grid.html) · [中文说明](notes/two-grid-points.md) · [32 页英文匿名稿](output/pdf/two-grid-points.pdf) · [换位判定](evidence/grid-switches.csv) · [长度表](evidence/grid-lengths.csv) · [例外反查](evidence/grid-ordinals.csv)

在两条斑点铺砌纸带的和中，权重每次增加 $1/(n-1)$ 时，极限预测有时少算一个非零格。取任意固定 $K\ge2$，对几乎所有长度，第 2 到第 $K$ 次换位都各有**恰好两个连续网格点**严格落在实际分界和预测分界之间。到长度 $M$ 为止，确有点数偏差的长度数为 $\Theta_K(\sqrt M)$，每个长度只计一次。见[主定理](lean/WordBases/FoldAdvanceTheorem.lean)和[上下界](lean/WordBases/FoldAdvanceSharp.lean)。

第二次换位有完整判据。从 675,000,001 到 $10^{12}$，共有 **5,810,954** 个长度出现三个点，其余都是两个点。可直接[计数](lean/WordBases/FoldAdvanceExact.lean)和[反查](lean/WordBases/FoldAdvanceInverse.lean)，也可查看[计数误差的全部子列极限](lean/WordBases/FoldAdvanceLimits.lean)。

在 $n=10^{12}+1$、$z=0.000029$ 时，前一篇的判据只能缩小到 310 或 311 格。现在[可以确定恰为 310 格](lean/WordBases/FoldAdvanceTrillion.lean)。同时能保证前 113 次换位都早于预测。读本会区分还不确定的点和真正的例外。

## 长纸带能保证多少次逐级换位？

[离线查询](cubic.html) · [中文说明](notes/cubic-switches.md) · [24 页英文匿名稿](output/pdf/cubic-switches.pdf) · [长度表](evidence/cubic-lengths.csv) · [权重区间](evidence/cubic-switches.csv)

两条长为 $n$ 的纸带分别切成若干段，在每段挑一格写入段长，其余格写零。把两行逐格相加。每对有序排法按总段数 $h$ 给对应的向量贡献 $z^h$。当权重 $z$ 增加时，总分最高的向量会改变非零格数。

**只要 $n-1\ge[32(K+2)]^3$，前 $K$ 次换位就一定逐级发生。** 从两格到 $K+2$ 格，每个格数都有一段权重能单独胜出。第 $r$ 次换位恰有 $r+1$ 和 $r+2$ 两种格数并列。权重再大，也不会退回到 $r+1$ 格或更少。这个长度是充分条件，没有证明最优。见[主定理](lean/WordBases/FoldGrowingTheorem.lean)、[整数立方根反查](lean/WordBases/FoldGrowingRoot.lean)和[定位误差](lean/WordBases/FoldGrowingUniform.lean)。

例如 $n=10^{12}+1$ 时，至少保证 310 次。在 $z=0.0000290135$ 时，所有赢家都恰有 311 个非零格。[Lean 样例](lean/WordBases/FoldGrowingTrillion.lean)用两个相邻分界的有理界证明了这个结论。这个定理只确定格数，同一格数可能有多个最优向量。

## 哪些长度会提前换位？

[离线读本](frequency.html)可以按纸带长度查询，也可以反查第几次发生。第 $10^{12}$ 个提前换位的长度是 $5\,063\,170\,598\,826$。[中文说明](notes/early-frequency.md) · [24 页英文审阅稿](output/pdf/early-frequency.pdf) · [长度表](evidence/early-frequency.csv) · [阈值表](evidence/early-distribution.csv)

两条纸带各切成若干非空段，每段挑一格写段长，其他位置写零。两行对应相加，每个有序排法按总段数 $H$ 贡献 $z^H$。当得分最高的向量刚从三格非零变成四格非零，到达理论预测的分界之前，有时还会再换一次四格赢家。这就是这里的提前换位。

从 $675\,000\,001$ 到 $n$，共有 $C(n)$ 个长度出现这种变化。其[自然密度](lean/WordBases/FoldFrequencyDensity.lean)为 $16/81$。[计算累计数](lean/WordBases/FoldFrequencyExact.lean)与[反查长度](lean/WordBases/FoldFrequencySelect.lean)各用一次整数平方根。令

$$
Y(n)=\frac{81C(n)-16n+10\,801\,080\,027}{4\sqrt{n/27}}.
$$

等概率选取适用长度，$Y$ 的极限分布在 $[35,57]$ 上均匀。只选提前换位的长度或只选没有提前换位的长度，也有各自的[一致误差界](lean/WordBases/FoldFrequencyConditional.lean)，并趋于同一个均匀分布。[每个极限值](lean/WordBases/FoldFrequencyCluster.lean)都能由前一项不提前换位、后一项提前换位的一对相邻长度同时逼近。25 个新增 Lean 模块包含 155 条具名定理。[整数复算](checks/early_frequency.py)另行检查查询、分组和阈值计数。

## 四格不变，赢家会换多少次？

在[间距读本](gaps.html)里，把长度从 $10^{12}$ 改成 $10^{12}+1$。两者在 $6.75<X<6.751$ 内都换了 19 次。后一条纸带在更早的区间还换了一次。每次并列时可以看到两个不同的最优向量，点击“末次”会直接跳到最后一次并列。[中文说明](notes/gap-switches.md) · [24 页英文审阅稿](output/pdf/gap-switches.pdf) · [24 组端点](evidence/gap-switches.csv)

记 $X=(n-1)z^2$，真实的第二次换位点为 $\tau$，预测点为 $s=\sqrt{27/(4(n-1))}$。从 $n=675\,000\,001$ 起，两个端点各有唯一的四格赢家。它们的外间距[可用整数平方根计算](lean/WordBases/FoldOrbitInteger.lean)。令

$$
d_\tau=\left\lfloor\frac{89+\sqrt{1728n+4465}}{54}\right\rfloor,\quad
d_s=\left\lfloor\frac{57+\sqrt{1728n+1305}}{54}\right\rfloor,\quad
k_e=\left\lfloor\frac{n+2-d_e}{3}\right\rfloor.
$$

在 $(\tau,s)$ 内恰好变 $k_s-k_\tau$ 次，至多一次。[整数判据](lean/WordBases/FoldOrbitBlocks.lean)给出全部发生条件。从 $n=675\,100\,001$ 起，对于任意固定的 $6.75\le u<v\le6.751$，在 $u<X<v$ 内的[变化次数](lean/WordBases/FoldOrbitScale.lean)与 $\frac{2\sqrt{n-1}}{3}(1/\sqrt u-1/\sqrt v)$ 相差不到 $1.0001$。31 个新增 Lean 模块含 171 条具名定理。[整数程序](checks/gap_switches.py)另行复算得分、并列点和换位次数。

## 第二次换位附近，哪四格会赢？

在[四格读本](quartet.html)中选“舍入陷阱”。当 $n=675\,054\,001$、$z=5/50002$ 时，连续估计的外间距为 $225\,011\,333.4$，唯一最优向量却取 $225\,011\,334$。同一长度还有一个权重，让两种不同间距的四格向量并列。[中文说明](notes/four-sites.md) · [24 页英文审阅稿](output/pdf/four-sites.pdf) · [18 个第二次换位区间](evidence/quartet-roots.csv)

令 $N=n-1$。在 $0<z\le10^{-4}$ 且 $6.749\le Nz^2\le6.751$ 时，[分类定理](lean/WordBases/FoldQuartetMaximum.lean)将所有最优向量缩小到至多四个候选。三格取中点或其镜像。四格在 $0,k,N-k,N$ 写 $k,n-k,n-k,k$，其中 $k$ 取 $\lfloor(n-2/z)/3\rfloor$ 或下一个整数。用[二次式](lean/WordBases/FoldQuartetTest.lean)判定间距，再与三格得分比较，保留所有等号。

从 $n=675\,000\,001$ 起，[第二次换位](lean/WordBases/FoldQuartetSecond.lean)一定落在这个区间。设 $s=\sqrt{27/(4N)}$，则[余项界](lean/WordBases/FoldQuartetSeries.lean)给出

$$
\left|N(s-\tau_{n,2})-2-\frac{11}9s+\frac{1520}{729}s^2\right|\le20s^3.
$$

所以在 $s-2/N$ 处已经只有四格向量能赢。41 个新增 Lean 模块共含 171 条具名定理。[整数程序](checks/four_sites.py)另行检查短纸带、舍入反例和换位区间。

## 换位提前了多少

打开[换位读本](motion.html)，在 $n=8\,272\,323$ 时比较旧预测值、修正值与真实换位点 $1/1231$。把余项放大，就能看到修正后还差多少。[中文说明](notes/transition-shift.md) · [20 页英文审阅稿](output/pdf/transition-shift.pdf) · [首次换位区间](evidence/shift-first.csv) · [后续长度界](evidence/shift-powers.csv)

记 $N=n-1$，$\gamma_1=2+2\sqrt3$，$\gamma_r=(r+1)^{r+1}/r^r$（$r\ge2$）。对每个固定级数 $r$，换位点满足

$$
\tau_{n,r}=\sqrt{\gamma_r/N}-\frac{a_r}{N}+O_r(N^{-3/2}),\qquad
a_1=2+2/\sqrt3,\quad a_r=2\ (r\ge2).
$$

在旧预测值 $\sqrt{\gamma_r/N}$ 处，充分长的纸带恰有 $r+2$ 格非零的向量能赢。[一致估计](lean/WordBases/FoldShiftedUniform.lean)、[误差界](lean/WordBases/FoldShiftedRate.lean)、[取值判别](lean/WordBases/FoldShiftedChoice.lean)和[首次余项的严格夹界](lean/WordBases/FoldShiftedSharp.lean)包含在 35 个新模块的 130 条具名定理中。第 15 页最后一个极限原由有限不等式在纸面推出，现已[形式化](lean/WordBases/FoldQuartetLimits.lean)，具体长度表由[有理数程序](checks/transition_shift.py)复核。

## 最优向量有几格非零

打开[非零格数读本](switches.html)。默认的 8 格纸带在 $z=13/20$ 时，唯一最优向量为 $(2,0,6,0,0,6,0,2)$。把滑块从左拖到右，非零格数从 2 跳到 4，再跳到 8。切换到长纸带，点选 3 → 4 格，两个极限分支在 $X=27/4$ 相交。[中文说明](notes/support-switches.md) · [20 页英文稿](output/pdf/support-switches.pdf) · [非零格数及全部短向量](evidence/support-switches.csv)

**长度足够大后，预先指定的前若干级都会按顺序出现。** 固定任意正整数 $K$。所有足够大的长度 $n$ 都有前 $K$ 个严格递增的正分界权重。第 $r$ 次换位时恰有 $r+1$ 和 $r+2$ 两种最优格数，更高权重下不会降回 $r+1$ 格或更少。令 $\gamma_1=2+2\sqrt3$，$\gamma_r=(r+1)^{r+1}/r^r$（$r\ge2$），则分界位置满足 $\tau_{n,r}=\sqrt{\gamma_r/(n-1)}+O_r((n-1)^{-1})$。

34 个 `FoldDilute` 模块新增 159 条具名定理，覆盖[联合极限](lean/WordBases/FoldDiluteLimit.lean)、[单调性](lean/WordBases/FoldDiluteMonotone.lean)、[有限段](lean/WordBases/FoldDiluteSequence.lean)、[第二次换位的数值界](lean/WordBases/FoldDiluteExplicit.lean)和[收敛速度](lean/WordBases/FoldDiluteTheorem.lean)。长度 2 至 8 的全正权重分类由[整数程序](checks/support_switches.py)另行验证。这里没有断言同一格数下向量唯一，也没有对任意短纸带断言逐级出现。

## 两端能赢到哪一格

打开[端点试算](ends.html)，先看 $z=1/1000$。长度 5,457,795 时，只有首尾分别写上长度的向量最优。点一下「L + 1」，最优解变成两种互为镜像的三点向量。换成 $1/1231$，会在 8,272,323 格看到一次精确并列。[五格手算和证明路线](notes/sparse-ends.md) · [21 页英文稿](output/pdf/sparse-ends.pdf) · [20 组整数记录](evidence/sparse-ends.csv)

把两条纸带各自切成非空的连续段，每段挑一格写段长，其余填零，再逐格相加。每种有序拆法按两行的总段数 $H$ 贡献 $z^H$。我们问的是哪种和向量收集到的总权重最高。

- 对 $0<z\le1/512$ 和 $n\ge3$，[最后长度公式](lean/WordBases/FoldEndsCutoff.lean)只用一次开方和一次比较。两端一旦落败就不再返回。当 $(n-1)z^2\le11/2$ 时，[全部最优向量](lean/WordBases/FoldEndsWindow.lean)只可能是两端、中央三点或其镜像。更长时仍可排除两端，未给出完整名单。
- 固定 $n\ge1\,429\,155$，在所有正实权重上有[唯一分界](lean/WordBases/FoldEndsTransition.lean)，且分界随长度严格减小。恰在分界时，奇数长度有两个最优解，偶数长度有三个。
- 小权重下，[奇数长度的有理并列](lean/WordBases/FoldEndsOdd.lean)恰由一条无穷递推给出。[偶数长度](lean/WordBases/FoldEndsClassification.lean)得到整数判据，扫描至分母一百万没有找到例子。有限搜索没有排除更大的分母。

## 两个临界点

打开[带权读本](marked.html)，把权重设为 $4/5$，看全 2 向量怎样在长度 3 落后，同时保持最快的长期增长。[中文导读](notes/marked.md)从三格纸带开始。

| 所问的问题 | 结论 | 如何核对 |
|---|---|---|
| 任选若干个共同切点或任意段 | 每一阶组合计数都由全 2 达到最大。只有长度 2 选 1 个共同切点时，另有 $(1,3)$ 和 $(3,1)$ 并列 | [共同切点](lean/WordBases/FoldMomentCells.lean) · [任意段](lean/WordBases/FoldMomentHeight.lean) · [逐阶表](evidence/marked-moments.csv) |
| 全 2 何时对每个长度都最大 | 当且仅当 $z\ge\sqrt{\sqrt3-1}\approx0.855600$。分界处只有长度 3 多出 $(3,0,3)$ | [17 页证明](output/pdf/marked-cuts.pdf) · [Lean 充要条件](lean/WordBases/FoldPeakThreshold.lean) · [整数不等式](evidence/marked-threshold.csv) |
| 低于这个分界时，谁在长度 3 取到最大值 | 只有 $(3,0,3)$。在 $z=4/5$ 时恰为全 2 总权重的 $1025/928$ 倍 | [Lean 唯一性](lean/WordBases/FoldPeakThreePeak.lean) · [精确复算](evidence/finite-tilt.log) |
| 哪种排列增长最快 | 最大总权重的指数增长率等于 $\max_{k\ge1}\Lambda(k)^{1/k}$，其中 $\Lambda(k)$ 是 $X^2=kz^2X+2z^2$ 的正根。间距 1 从约 $0.697814$ 起最优 | [15 页证明](output/pdf/spacing-rates.pdf) · [Lean 极限](lean/WordBases/FoldSpaceLimit.lean) · [前 32 次变化](evidence/spacing-crossings.csv) · [精确区间](evidence/spacing-rates.csv) |

[实数极限](lean/WordBases/FoldSpaceLimit.lean)和[间距分类](lean/WordBases/FoldSpacePhases.lean)已由 Lean 证明，覆盖全部正实权重和任意长度。每个正整数间距都有自己的最优区间。分界点恰好有两个相邻间距并列。首个分界在 0.697814180685 和 0.697814180686 之间。[20 个权重](lean/WordBases/FoldSpaceSamples.lean)和[32 个分界](lean/WordBases/FoldSpaceTables.lean)均有整数证书。

**试一个上界。** 在读本的“检验一个上界”中输入候选底数，或运行 `python -B checks/spacing_certificates.py --trial 1/2 1.1`。当 $z=1/2$ 时，真实最优间距是 8。要否定 $1.1^n$ 是统一上界，检查间距 9 就够了。这个[单间距判据](lean/WordBases/FoldSpacePivot.lean)同时排除任意固定倍数的上界。证明见增长率稿第 12 页。

**最大值能高出多少？** 比值取最大总权重除以全 2 的总权重。第一个临界点以下，它最终超过任何给定常数。从第一个临界点起，比值对所有长度都有同一个上界。到第二个临界点起，比值恒为 1。两个点及等号均有 Lean 证明，见[精确分界](lean/WordBases/FoldPeakCritical.lean)、[比值](lean/WordBases/FoldPeakComparison.lean)和[中间区间](lean/WordBases/FoldPeakSynthesis.lean)。读本可以切换长度 1 至 6，也可以运行 `python -B checks/finite_tilt.py --weight 4/5` 核对精确分数。

第二个临界点以下，任意长度的最大向量尚未完全分类。关于最优向量的稳定性、按余数类收敛的首项和带权偶数宽度的改进上界仍为纸面证明。间距公式计算的是指定向量的有序拆法，整体新增数的精确增长率仍未确定。

## 新增解能有多少

双击 [错位反射读本](golden.html)，在宽度 305 下选一组解，看七段如何恰好抵消。也可以逐位拆分一对向量，或计算固定轻行数时的截止值。[中文说明](notes/golden.md) 从六行例子所用的切点判据出发。下面只看两个相邻权重、每词至多含一个零、偏移由 0 到 1 的首次新增。宽度为 $N$，重行数为 $H$，$A_N$ 表示对全部高度求和的新增数。

| 已知到哪一步 | 结论 | 依据 |
|---|---|---|
| 构造下界 | $N=305$ 已构造出超过 $1.4419\times10^{39}$ 组。对任意小于黄金比例的正有理数 $r$，有无穷多个宽度 $N$ 在某个高度上的新增数超过 $r^N$ | [10 页构造稿](output/pdf/displaced-reflection.pdf) · [Lean](lean/WordBases/GoldenLimit.lean) · [各高度](evidence/golden-heights.csv) |
| 两个自由分段 | 给相加后的向量找有序拆法，最大重数为 $(2^{L+1}+(-1)^L)/3$，只有全 2 达到。相减时，长度 $L>0$ 的最大值为 $F_{2L}$ | [加法](lean/WordBases/FoldPairMaximum.lean) · [减法与带权界](lean/WordBases/FoldPairAtom.lean) · [枚举](evidence/concentration-fibers.csv) |
| 全局增长 | $(1+\sqrt5)/2\le \limsup A_N^{1/N}\le(5+\sqrt5)/4$。只看偶数宽度，上界降为 $(9-\sqrt5)/4$。整体上界和带权极限是纸面推导 | [21 页集中估计稿](output/pdf/pascal-concentration.pdf) · [有限复算](evidence/concentration.log) |
| 固定轻行数 | 给定 $Q$，有明确的整数截止值，达到后若 $N-H\le Q$ 就只有继承解。截止值只作充分条件 | [9 页整数证明](output/pdf/light-cutoff.pdf) · [Lean](lean/WordBases/LightCutoff.lean) · [位数](evidence/sparse-bits.csv) |

[七组样本](evidence/golden-witnesses.json) 中三组还从原始递推计算了 305 阶行列式。构造总数是下界，精确增长率留待研究。局部计数的形式化证明不涵盖集中估计稿里的外部维数定理和极限论证。

## 偏移一步，哪些基第一次出现

双击 [新增解读本](shift.html)，移动切点，或直接查看 [中文推导](notes/shift.md)。从六行的唯一例外开始，可以追到一个对任意大宽度成立的构造。两个相邻权重上，每个二进制词至多含一个零。记宽度为 $N$，重行数为 $H$，轻行数为 $q=N-H$。

| 问题 | 结果与范围 | 证据 |
|---|---|---|
| 可以把原矩阵缩到多小 | 任意偏移 $m$ 只需 $H+m$ 阶矩阵。第一次偏移的新增等价于区间中各有一个切点，且带符号的二项式和为 $\pm1$ | [压缩](lean/WordBases/ShiftGaps.lean) · [判据](lean/WordBases/ShiftCount.lean) |
| 有多少条重行才能无界增长 | 一条、两条时所有偏移只继承旧解。三条时首次新增在所有宽度中只有六行的一组。固定 $H$，首次新增数随宽度变化无上界当且仅当 $H\ge4$ | [22 页分类稿](output/pdf/first-arrivals.pdf) · [三条重行](lean/WordBases/ShiftTripleWords.lean) · [分界定理](lean/WordBases/ShiftThreshold.lean) |
| 能否在同一宽度同时增长 | 给定目标 $k$，有任意大的同一宽度 $N$，使 $4\le H\le\lfloor N/14\rfloor$ 的每种配置都至少新增 $k$ 组。另一构造在 $(N,H)=(65,15)$ 给出 831,402 组的下界 | [共同宽度](lean/WordBases/ShiftThreshold.lean) · [指数构造](lean/WordBases/ShiftExponential.lean) |
| 新增占初始的比例 | 所有配置的最大比例是 $O((\log N)^2/N^4)$。固定轻行数后，宽度充分大时没有首次新增。渐近部分为纸面证明 | [16 页密度稿](output/pdf/arrival-density.pdf) |
| 小宽度的确切数字 | 宽度 1 至 32 合计新增 75,505 组，按符号交叉计算。另在 $N\le10$、$m\le5$、$N+m\le12$ 的范围直接核对 4,184,818 对行列式 | [计数表](evidence/shift-counts.csv) · [原始矩阵](evidence/shift-raw.csv) · [读本测试](evidence/shift-browser.json) |

“首次新增”仅指偏移 0 到 1 的那一步。同一批节点在更晚偏移可能还有别的解加入。上述构造给出的下界无需依赖计数表。两篇匿名稿均在末页标注 AI 辅助范围，尚未经过同行评审，也未确认历史首创性。

## 读一个空隙，求出行列式

双击[交互读本](path.html)。[中文推导](notes/path.md)从同一个九行例子出发，说明如何把词集换成一组箭头，再反向恢复。也可以改动整数点和函数值，看哪些数据能插值。读本可以离线使用。

| 要看什么 | 结论和边界 | 入口 |
|---|---|---|
| 两个相邻权重 | 初始偏移 0 时，行列式的正绝对值恰为 1 至轻行数加一。每个大小的计数、最大值唯一性、奇异数和完整双射都有 Lean 证明 | [16 页英文稿](output/pdf/adjacent-layers.pdf) · [分布](lean/WordBases/PathCount.lean) · [对应](lean/WordBases/PathRefined.lean) |
| 只有一行较轻 | 每个词至多一个零时，任意偏移下的单位解数为 $h+1+2\max(0,2h+2-N)$。名单只需统一追加 1 | [名单与计数](lean/WordBases/EdgeAll.lean) |
| 整数值多项式插值 | $N$ 个不同整数点上，若 $D\le N$，任意整数赋值都可用次数至多 $D$ 的整数值多项式实现，当且仅当点集直径至多 $D$。令 $D=N+1$ 时有任意大的反例 | [10 页英文稿](output/pdf/interpolation.pdf) · [判据](lean/WordBases/SpareCutoff.lean) · [无界族](lean/WordBases/SpareSharp.lean) |
| 检查原始数据 | 478,192 组相邻词集、122,349 个单轻行候选、16,384 组平移归一化的整数点集 | [词集检查](evidence/paths.log) · [插值检查](evidence/interpolation.log) · [浏览器记录](evidence/path-browser.json) |

相邻两层的完整分布限于初始偏移。六行例子从 65 组增到 66 组，见英文稿第 15 页。保序部分单射收缩映射的计数已有[发表文献](https://doi.org/10.55016/ojs/cdm.v19i2.62669)和 [OEIS A094864](https://oeis.org/A094864)。本包给出与词集的双射及空隙标记，未确认全球首创性。插值稿的余核同构、指数乘积公式以及两层稿的生成函数和极限定律目前有纸面证明。

## 八组解什么时候变成九组

双击[第九组解](fixed.html)，默认显示 `1 4 4 4 7 7 7 7` 在偏移 1 时新增的一组。十进制词码 62 写成二进制是 `111110`，所以这组解不可能由旧解统一追加 1 得到。[中文推导与复算](notes/fixed.md)和[22 页英文稿](output/pdf/fixed-multiplicity.pdf)说明为什么八组恰好是门槛。

**每个词至多一个零**时，初始至多七组就永远不会出现新解。初始恰好八组且后来增加的表，以这个八行例子为第一段，后面可以接任意多段等权段。偏移 1 增到九组，此后只需统一追加 1。比如 16 行时，恰有八组解的表从 40,353 张减到 40,225 张，差的 128 张对应后八行的所有切法。读本的计数页可以查询零至一万行的前八类表数。

| 结论 | 证据 |
|---|---|
| 八行例子的完整名单，追加等权段的构造 | [八组](lean/WordBases/SharpEight.lean)、[九组](lean/WordBases/NineExact.lean)及[扩展](lean/WordBases/GrowingFamily.lean)都有无条件 Lean 证明 |
| 初始解数至多 $K$ 时有与表长无关的统一稳定界，任意正解数都有首段递推 | [稳定界](lean/WordBases/SmallLimit.lean)、[递推](lean/WordBases/FactorSlices.lean)均由 Lean 证明 |
| 首次增加的完整分类和[一至八组的八条公式](evidence/fixed-series.json) | [差分法](checks/fixed.py)和[整数多项式法](checks/fixed_again.py)核对 22 个前缀的[全部名单](evidence/fixed-pieces.json)。[全表分类的 Lean 推论](lean/WordBases/SmallChanges.lean)保留局部前提 `SmallPieces` |
| 固定解数 $k$，表数除以 $2^n$ 后最终是次数恰为 $\Omega(k)$ 的多项式，素因子按重数计 | 英文稿第 8 至 14 页的数学证明，含非等权段位置的极限分布，尚未完整形式化 |

## 每个词至多一个零时，哪些表恰有一组、两组或三组解

双击[分段验算读本](few.html)。默认例子 `2 2 5 5 5 5` 在任意非负偏移处都恰有三组解。点击右箭头，观察重行的两个缺位和二阶行列式怎样变化。展开矩阵可核对三个有符号行列式。[中文图解与推导](notes/three.md)和[12 页英文稿](output/pdf/three-solutions.pdf)从头证明这条分类。选择“两解例题”可对照[一解与两解的中文推导](notes/one-or-two.md)及[8 页英文短文](output/pdf/one-or-two.pdf)。

从零编号，在每个 $c_i=i$ 的位置后切开，各段减去起始编号。全表解数等于各段解数的乘积。长度为 $N$ 的等权段只有一组解。去掉所有等权段后，可按下表判断。

| 剩下的段 | 全表解数 |
|---|---:|
| 没有 | 1 |
| 一段，$N\ge4$，开头是一个 1，其余都是 $N-1$ | 2 |
| 一段，$N\ge6$，开头是一个或两个 2，其余都是 $N-1$ | 3 |
| 其他情况 | 至少 4 |

例如 $(1,2,2)$ 有四组解，四、五行以一个或两个 2 开头、其余全是 $N-1$ 的四张短表分别有 7、9、5、5 组解。后四个精确值来自[有界枚举](evidence/three-short.csv)，Lean 各验证了四组见证，足以排除三解。

$n\ge6$ 时，一解、两解、三解表分别有 $2^{n-1}$、$(n-2)2^{n-5}$、$(n-4)2^{n-6}$ 张。三类表的每个解都来自给偏移零时的词追加相同个数的 1。若有新解在正偏移才首次出现，则在偏移零至少已有四组解。上述[分类](lean/WordBases/SingleThree.lean)、[计数与稳定性](lean/WordBases/ThreeStable.lean)均有 Lean 证明，无需小规模枚举假设。[逐行计数](evidence/three-counts.csv)列至 64 行。读本会根据逐段乘法给出更多精确值，遇到其余段时仅报告构造下界。

## 每个词至多一个零时，解数什么时候不再增加

双击 [一枚零的位置](single.html)，打开默认的八行、偏移 7。点偏移 6 可以看到那一步没有新增。切换到“截至此步”可查看全部已有解，选择“只看这张权重表”会同步更新左侧计数。展开“词码和行列式计算”可查看两种矩阵。页面自带完整索引，单独保存也能离线使用。

设一段有 $n$ 行，使用从第 $m$ 列开始的 $n$ 个分块系数。每行的权重写成 $m+i$，称 $i$ 为相对权重，$m$ 为偏移。固定相对权重，让偏移增加一，给所有词末尾追加一个 1 就能保留原解。新解可能在更晚的偏移才出现。

**任意段长都有可计算的稳定界。** 若某行的第一个零前面有 $k$ 个 1，则 $k+1$ 必须整除 $1$ 到 $i+1$ 的最小公倍数。这条限制允许后面还有任意多个零。若再限制每词至多一个零，每个相对权重只有有限个候选，超过稳定界之后的解只能从前一步统一追加 1 得到。

| 行数 | 偏移 0 | 最终组数 | 从偏移 1 起每次新增 |
|---:|---:|---:|---|
| 1–4 | 1、2、8、41 | 与偏移 0 相同 | 无 |
| 5 | 305 | 306 | 1 |
| 6 | 2,611 | 2,619 | 7、0、1 |
| 7 | 26,466 | 26,536 | 54、14、2 |
| 8 | 289,598 | 290,559 | 777、115、58、8、2、0、1 |

六行在偏移 1 和 2 时都是 2,618 组，偏移 3 时又多一组。八行的最后一次增加发生在偏移 7。仅凭相邻两次数量相等，不能判断是否已经稳定。

[一般整除定理](lean/WordBases/FirstZero.lean)、[最终稳定](lean/WordBases/SingleStable.lean)和[五行严格增加](lean/WordBases/SingleJump.lean)由 Lean 证明。表中精确总数用两种独立算法枚举。Python 用整数重算全部 320,072 组，并单独穷举到六行。见论文第 58 至 60 页和[中文复算说明](notes/one-zero.md)。

[各段汇总](evidence/single-counts.csv) · [全部解的索引](evidence/single-lists.csv) · [候选行字典](evidence/single-pool.csv) · [按相对权重分组](evidence/single-profiles.csv) · [1,040 组晚出现的词码](evidence/single-arrivals.csv) · [运行日志](evidence/single.log)

## 任意高度的两份精确三行名单

取末段高度 $h\ge2$，三行权重是 $(h,h,h)$ 或 $(h-1,h,h)$。下面两份名单有重叠。

- **九组。** 至少两个词有 $h$ 个 1 且各自至多有一个零，第三词不限长。两类权重分别有 4 组和 5 组，把每词长度上限设为 $h+1$、$h+2$、$h+3$ 时，两类合计分别为 6、8、9 组。
- **四组。** 三个词都有 $h$ 个 1 且各自至多有两个零。完整名单由十进制码 `3 5 6`、`3 6 10`、`5 6 10`、`9 10 12` 构成，给每个词末尾追加 $h-2$ 个 1。连续拼接 $a$ 个这样的等重三行段，得到恰好 $4^a$ 组解。

两份名单都不依赖高度 8 的外部枚举。见论文第 54 至 58 页、[九组定理](lean/WordBases/NearLists.lean)、[四组定理](lean/WordBases/SecondLists.lean)、[拼接计数](lean/WordBases/ZeroProducts.lean)和[独立核对](checks/short_words.py)。

## 同一行的两个可行零串长度

把等重三行中的一个词写成 `1` 接 t 个 `0` 再接固定后缀，后缀以 `1` 开头。另两词固定。用最后三列算出的行列式绝对值为 1，称 t 可行。

**高度不超过 27 时，两个不同的可行 t 只能是 0 和 1。** 此时两组解来自十进制码 `3 6 10` 和 `5 6 10`，给各词统一追加相同数目的 1，并允许交换固定两词。若 1 和 2 能同时可行，则变化词在其固定后缀开头的 `110` 之后还得有一位 0，且这一位之前至少有 28 个 1。更高处是否存在这种解仍未确定。

见论文第 34 至 39 页和 [PairRange](lean/WordBases/PairRange.lean) 中的 `late_zero`、`gap_through_27`。这两条定理不依赖外部枚举。[独立核对](checks/odd_paths.py) 的 36,726 个节点见[统计](evidence/odd-paths.log)。这个结论固定了另外两个词，下一节的全体三行计数涉及不同的问题。

## 任意高度的三行段

按每个词中 1 的个数排序，从 0 编号。若某项的权重等于位置，在该项后切开。**第一段至多四行，其余各段至多三行**的可行权重表都只有有限多组解。三行末段的高度不再受限，详见论文第 31 至 33 页。特别地，`2 2 2 | 5 5 5 | 8 8 8` 恰有 343 组解，计数用到了第 40 至 44 页的有限计算。若再接一段 `11 11 11`，仍可证明有限且至少有 2,401 组。

这类表称为短段表。对 $m\ge2$，其张数为 $3\cdot2^{m-2}-1+3[m\equiv1\pmod3]$。每词至多 $m+5$ 位时，可以构造出 $W_m$ 组不同的解，$W_2,W_3,W_4$ 分别为 2、16、130，从五行起满足
$$W_m=W_{m-1}+W_{m-2}+15W_{m-3}.$$
论文第 46 至 48 页给出了误差恒等式和名单恰好完整的充要条件。

| 行数 | 短段表 | 已列出的解 | 全长解数 |
|---:|---:|---:|---:|
| 5 | 23 | 176 | 176 + δ |
| 6 | 47 | 546 | 546 + 2δ |
| 7 | 98 | 2,672 | 2,672 + 18δ |
| 8 | 191 | 5,858 | 5,858 + 35δ |
| 9 | 383 | 16,720 | 16,720 + 83δ |

δ 表示四词解在已知 130 组之外的组数。全长一列用到了高度 5 至 8 的有限计算。上表只统计短段表，五份名单在每个词至多 $10^{498}$ 位时完整。**δ 是否为零仍待证明。**

高度指末段最后一行从零起算的位置。论文第 42 至 44 页结合计算证明，高度 6、7、8 的三行末段只要行列式为单位，三个词就都以 1 结尾。一起删掉最后一位可以降到前一高度。结合高度 5 的结果，三行等权恰有 7 组，混合权重恰有 8 组。这里没有词长限制。

高度 6、7 的[逐轮计数](evidence/seven-stages.csv) · [19 个候选](evidence/seven-classes.csv) · [复算记录](evidence/seven.log) · [Lean 的有限前提](lean/WordBases/DescentList.lean) · [八词计数](lean/WordBases/EightExcess.lean)

高度 8 的[逐轮计数](evidence/eight-stages.csv) · [201 个候选和余数](evidence/eight-classes.csv) · [分片原始记录](evidence/eight-batches.txt) · [变更分片后的复算](evidence/eight-recheck.log) · [新增 32 个分片](evidence/eight-repeat.txt) · [Lean 最后排除](lean/WordBases/OuterList.lean) · [九词计数](lean/WordBases/NineExcess.lean)

C++ 与 Rust 分别用分块坐标和普通幂系数穷举。高度 8 的第十轮剩下 197 个等权候选和 4 个混合候选。模 2592 后还剩 52 个，模 2161 后全部排除。Lean 内核验证周期、原有 19 个和新增 201 个候选的最后排除与后续推导。前十轮是否列全分别由 `Window.Descent.Cover` 和 `Cover8` 表示，保留为外部前提。五至九词的数字还用到高度 5 的两项单独计算。

[按序号查看构造](index.html#shortDemo) · [推导和范围](notes/short-pieces.md) · [25,972 组明细](evidence/short-lists.csv) · [分长度统计](evidence/short-lengths.csv) · [至二十行的下界](evidence/short-counts.csv) · [复核输出](evidence/short-pieces.log)

## 最大词长和增长率

在读本里选择行数，再切换最长词的上限。九行时，把上限从 8 位调到 9 位，构造数从 3,562 增为 10,394。十四位时 16,720 组全部可见。对任意行数，读本统计的都是这套构造。

从构造得到的所有组中等概率抽取一组，最长词超过行数的位数在 −1 到 5 之间。当行数增大时，最长词不超过行数加两位的概率趋向 5,940 / 6,561，约为 90.53%。[长度分布与条件](notes/short-pieces.md) 给出全部七档概率。[独立计算](checks/boundary.py) 从原始小词表核对这张表及读本的 140 个计数，见[运行记录](evidence/boundary.log)。

若每个高度的两类三行结尾合计都只有 15 组，全部短段解也服从相同的极限分布，四词是否有遗漏不会改变这些比例。但它会改变总量的首项系数。若某个高度出现第 16 组，哪怕把长度限制在最短的 $m-1$ 位，全部短段解数除以 $3^m$ 也会趋于正无穷。论文第 49 至 53 页给出证明。高度 8 以后的情况仍未确定。

## 四张六词权重表的全部解

把六个二进制词按其中 1 的个数排序，忽略同权重词的先后。下表的 $L$ 是每个词允许的最大位数。四种情形在六位以下都无解，最后一列统计任意词长。

| 权重表 | $L=6$ | 7 | 8 | 9 | 10 | 11 | 不限长 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `1 2 2 / 5 5 5` | 6 | 24 | 30 | 36 | 36 | 42 | **42** |
| `1 2 2 / 4 5 5` | 30 | 42 | 48 | 48 | 48 | 48 | **48** |
| `2 2 2 / 5 5 5` | 6 | 24 | 35 | 42 | 42 | 49 | **49** |
| `2 2 2 / 4 5 5` | 30 | 42 | 56 | 56 | 56 | 56 | **56** |

斜线处可把行列式拆成两个三阶行列式。前段有 6 或 7 种选择，后段有 7 或 8 种。后段为 `4 5 5` 时，除去给旧解补上 `111` 的 6 种选择，还有十进制编码为 `39, 31, 91` 和 `39, 31, 155` 的两组。它们分别在七位和八位时出现。

打开读本的“按权重”，点“六词完整名单”下的任一按钮，再点数字查看累计组数。[195 组明细](evidence/exact-six.csv) 按权重排序，同权重按编码递增。表中两个带符号行列式均按此行序计算。完整性仅针对这四种权重。

**验证范围。** 论文第 40 至 41 页及第 45 页给出推导。Lean 在 `Window.cleared = true` 或 `Window.checkedMix = true` 的相应前提下，证明完整名单和每个 $L$ 的计数。[单独的 Lean 程序](lean/CheckFortyTwo.lean) 运行两项有限检查，均[返回 true](evidence/lean-six.log)。[Python](checks/top_three.py) 用普通幂系数复算，[C++](checks/top_three.cpp) 用分块坐标复算，十二步计数[逐行相同](evidence/top-three.log)。这四张表不依赖四词问题的筛选前提。高度 6 另有上述逐位下降的复核。

## 绝大多数可行权重表有无穷多组解

从所有长度为 $m$ 的可行的非降权重表中等概率选一张。随着 $m$ 增大，有无穷多组解的比例趋于 **100%**。更具体地说，若 $E_m$ 是解集有限的权重表数，则

$$
\frac{E_m}{C_m}\le (2m+1)(m+1)\left(\frac{5261}{5488}\right)^m.
$$

从 $m=451$ 起，至少 $m/(m+1)$ 的表有无穷多组解。论文第 28 页定理 24 和 [Density.lean](lean/WordBases/Density.lean) 给出证明。451 是这条估计的保证范围。每一阶仍有解唯一的权重表。

最容易记住的判据是**同一个权重出现至少五次**。把一个五词无穷族放在对应的五列里，其他位置可以用标准行补齐。更一般地，已知模式只要在权重表中出现相应次数，所选行不必连在一起。读本的“跨行插入”展示了一个原先只检查末段时会遗漏的例子。

| 阶数 | 可行权重表 | 已证有限 | 已证无穷 | 未判定 |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 42 | 23 | 8 | 11 |
| 6 | 132 | 47 | 53 | 32 |
| 12 | 208,012 | 3,071 | 193,170 | 11,771 |
| 20 | 6,564,120,420 | 786,431 | 6,547,950,604 | 15,383,385 |

[分阶统计](evidence/packing.csv) 的口径见[中文推导](notes/权重分类.md)。有限一列采用论文第 46 页的短段判据，无穷一列用 47 个已核验模式逐一匹配。前十二阶做了全表遍历与递推对照。其后至二十阶只需递推未命中的单段。未判定的表仍然有解。

点击“四个自由参数”，可以把两个六词构造的零串分别拉长。论文第 29 至 30 页还证明，对任意固定的 $0<\gamma<252457/3451904$，除去比例指数衰减的例外，至少可以放入 $\gamma m$ 个独立参数。该加强结论有纸面推导和精确分数复核。

## 从一个例子看一般规律

打开读本的“按权重”，输入 `1, 2, 2, 5, 5, 5`。标准解为 `2, 5, 3, 55, 47, 31`。把第二行的 5 换成 6，或把第五行的 47 换成 87，都会得到新的幺模基。两处同时替换仍然有效。再拖动序号滑块，可以逐一查看两段各自选用三词解得到的 $6\times7=42$ 组构造。[乘积定理](lean/WordBases/Products.lean) 给出了这个下界。结合上面的完整性结论和 [Outside.lean](lean/WordBases/Outside.lean)，其中恰有 2 组词尾长度互异，另外 40 组都有重复。

**固定权重后，不可能恰好有 2、3、4 或 5 组解。** 把 m 个词的权重从小到大排列为 $b_0,\ldots,b_{m-1}$，位置从 0 开始。

1. 只要某个位置违反 $i\le b_i<m$，便无解。否则按 $2^{b_i+1}-2^i-1$ 取各行的十进制编码，得到标准解。
2. 在每个 $b_i=i$ 的位置之后切开。每段都只有一项或两项时，忽略行顺序后解唯一。若有更长的段，只改标准解的一行便能给出另一组。
3. 每个词至多 $m+1$ 位就足以判断不限词长时的唯一性。对所有 $m\ge3$ 这个界最优。完整解集可能包含更长的词。
4. 若首段为 `1, 2, 2`，其余段的长度都至多为 2，则不限词长时恰好有 6 组解。其余可行的多解排列至少有 7 组，包括无穷多组的情形。

第 23 至 24 页的定理 18、19 给出了证明。以六词为例，可行权重排列有 132 种，其中 13 种解唯一，3 种恰有 6 组解，116 种至少有 7 组。可在读本选择“恰好 6 组”或“三词等权”逐个查看。

| 至少要找到的组数 $j$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 只需检查的每词长度上限 | $m$ | $m+1$ | $m+1$ | $m+1$ | $m+2$ | $m+3$ | $m+5$ |

若不限长度有至少 $j$ 组，表内长度就足以找到 $j$ 组。三词等权的七组解按最长词排序为 3、4、4、4、5、6、8 位。这说明从第二组到第七组，没有哪个统一增量还能再减一位。

有解的权重排列共有卡塔兰数 $C_m$ 种。其中斐波那契数 $F_{m+1}$ 种只有一组解，另有 $F_{m-2}$ 种恰有六组，余下 $C_m-F_{m+1}-F_{m-2}$ 种至少有七组。$m<3$ 时恰有六组的排列数记为零。词尾连续 1 的个数互异的词族则恰有 $m!$ 组。详见[中文推导](notes/权重分类.md)、[一至八词的 2,055 种排列](evidence/profiles.csv)及[复核记录](evidence/profiles.log)。

## 所有权重合计与等权分类

空词记作 ε，十进制编码为 0。其余词用以 1 开头的二进制串表示。权重是串中 1 的个数。取 m 个词，要求各词权重小于 m，原始整数矩阵 T 的行列式为 ±1。下表忽略行排列。若权重全部相同，末列非零迫使共同权重为 m−1。

| 词数 m | 允许重复或不同权重 | 所有权重都相同 |
|---|---|---|
| 1 | 1 组 | 1 组 |
| 2 | 2 组 | 1 组 |
| 3 | 恰有 16 组 | 恰有 7 组 |
| 4 | 有限，已知 130 组 | **恰有 21 组** |
| ≥5 | 无穷多组 | **无穷多组** |

**四词等权的 21 组没有词长限制。** [原表](evidence/bases4.csv) 中权重列为 `3 3 3 3` 的 21 行就是完整名单。若允许不同权重，每个词不超过 $10^{498}$ 位时也有完整分类，即该表全部 130 行。不能由这个长度上限推断不限长度恰有 130 组。不限长度的总数有限，额外解只能来自第 12 页的方程，权重为 2、3、3、3。该方程是否有解仍待解决。

与原论文的联系在最大权重处最直接。设阶数为 $k\ge2$，最大权重 r 确实取到。当 $r=k-1$ 时，最小正 Gram 行列式的取等族正是上表中 m=k 的幺模族。当 $r\ge k$ 时，取 m=k−1 的族，再添一个由 r 个 1 构成的词。若 $r<k-1$，则没有正行列式。原始越位计数和等号判定见 [Kernel](lean/Sharp/Kernel.lean)、[Equality](lean/Sharp/Equality.lean) 和 [Attainment](lean/Sharp/Attainment.lean)。

## 可以直接算的例子

- 三词编码 9、12、136 对应 `1001`、`1100`、`10001000`。分块坐标中的平面点是 $(9,4),(12,9),(136,216)$，面积的两倍为 $|3\cdot212-5\cdot127|=1$。只搜索到 5 位会漏掉它和另一组最长词为 6 位的解。
- 五词编码 $(32\cdot 2^t+22,27,29,30,58)$ 中，每个词都恰有 4 个 1。第一行是在一个 1 后写 t 个 0，再接固定后缀 `10110`。任取非负整数 t，分块行列式始终为 −1。给每个旧词末尾加一个 1，再加入由 m 个 1 和一个尾零组成的词，就得到下一阶的等权幺模族。偶数编码能唯一识别新词，所以不同的旧族不会合并。
- 六词编码 $(8q+7,11,22,45,61,62)$ 是幺模基，当且仅当 q 的二进制中至多有两个 1。若词长至多 100 位，单这一构造就有 4,754 组，读本可逐个查看。[独立测试](checks/growth.py) 复算了所有实例。

## 证据边界

| 结论 | 证据 |
|---|---|
| 单零限制下的一解与两解表 | [SingleUnique](lean/WordBases/SingleUnique.lean)、[SingleTwo](lean/WordBases/SingleTwo.lean)、[TwoCount](lean/WordBases/TwoCount.lean)、[FewStable](lean/WordBases/FewStable.lean) 给出任意行数、任意偏移的结论。位置分配乘积下界见短文第 3、6 页 |
| 四种六词权重的精确计数 | [ExactSix](lean/WordBases/ExactSix.lean)、[Chart](lean/WordBases/Chart.lean) 和 [FourLists](lean/WordBases/FourLists.lean)。两个有限计算前提见上文 |
| 三行段的有限性 | [NoMotion](lean/WordBases/NoMotion.lean) 的 `Window.no_slide_all` 排除任意高度的等号，[GapBudget](lean/WordBases/GapBudget.lean) 给出首个零串的长度与个数限制。全长有限性还用到第 3、25 页的纸面论证 |
| 首个零串 | [GapTwins](lean/WordBases/GapTwins.lean) 给出相邻两解 0、1 的完整分类。[GapDichotomy](lean/WordBases/GapDichotomy.lean) 和 [ZeroHeights](lean/WordBases/ZeroHeights.lean) 给出 1、2 同时可行的必要条件。详见第 34 至 37 页 |
| 短段表数及有限性 | [ShortCount](lean/WordBases/ShortCount.lean) 给出递推和闭式，[ShortFinite](lean/WordBases/ShortFinite.lean) 显式保留四词、三行两类有限性前提 |
| 按段计数和完整性 | [CutProduct](lean/WordBases/CutProduct.lean)、[VisibleCount](lean/WordBases/VisibleCount.lean)、[VisibleError](lean/WordBases/VisibleError.lean)、[VisibleSharp](lean/WordBases/VisibleSharp.lean) 给出分段乘积、构造下界、误差恒等式和有界完整性等价。`excess_counts` 使用显式局部计数前提 |
| 逐位下降 | [DescentGrid](lean/WordBases/DescentGrid.lean)、[DescentList](lean/WordBases/DescentList.lean)、[DescentWords](lean/WordBases/DescentWords.lean) 连接有限检查和任意长度的词。[TerminalSets](lean/WordBases/TerminalSets.lean) 对所有长度给出末段集的对应 |
| 增长率和长度分布 | [Schedules](lean/WordBases/Schedules.lean)、[LeadingTerm](lean/WordBases/LeadingTerm.lean) 和 [SliceLaw](lean/WordBases/SliceLaw.lean) 核验有理数增长界及整数形式的极限判据。实数极限的换算、推论 34 与概率比值见正文 |
| 插入和无穷族 | [Rays](lean/WordBases/Rays.lean) 的整数逆矩阵判据、[Cover](lean/WordBases/Cover.lean) 的单段覆盖和 [Insertion](lean/WordBases/Insertion.lean) 的单区间插入。原始数据见 [rays.csv](evidence/rays.csv) |
| 例外比例上界与密度一 | [Density](lean/WordBases/Density.lean) 的 `exponential`、`typical`、`density_one`，无四词枚举前提 |
| 词尾互异的公式和重复数 | [Allotment](lean/WordBases/Allotment.lean)、[Aligned](lean/WordBases/Aligned.lean)、[Outside](lean/WordBases/Outside.lean) |
| 按权重判定存在性与标准构造 | [Runs](lean/WordBases/Runs.lean)、[Factorial](lean/WordBases/Factorial.lean) 和 [Catalan](lean/WordBases/Catalan.lean)。包含 $m!$ 与 $C_m$ 的计数 |
| 全长唯一性及最优界 | [Tail](lean/WordBases/Tail.lean)、[Tiles](lean/WordBases/Tiles.lean)、[Fibonacci](lean/WordBases/Fibonacci.lean)、[Rigidity](lean/WordBases/Rigidity.lean) 和 [Spectrum](lean/WordBases/Spectrum.lean)。一般的单行替换已形式化 |
| 1、6、至少 7 的分类和最优长度表 | [Multiplicity](lean/WordBases/Multiplicity.lean)、[Seeds](lean/WordBases/Seeds.lean)、[Forced](lean/WordBases/Forced.lean)、[Gap](lean/WordBases/Gap.lean)、[SixProfiles](lean/WordBases/SixProfiles.lean)。使用扩展自然数计数，含无穷解 |
| 多个长段的乘积下界 | [Products](lean/WordBases/Products.lean) 的 `blocks_bound`、`forty_two` 和 `twelve_example`。六词至少 42 组，十二词至少 2,401 组，分别对应论文第 24 页给出的两种特定权重 |
| 前缀替换与六词构造 | [Moments](lean/WordBases/Moments.lean)、[Prefix](lean/WordBases/Prefix.lean)、[Six](lean/WordBases/Six.lean) 和 [Growth](lean/WordBases/Growth.lean) |
| 两种坐标的行列式平方相同 | [Coordinates.lean](lean/WordBases/Coordinates.lean) 的 `det_block`，全阶 |
| 三词 16 组，等权 7 组 | [Triples.lean](lean/WordBases/Triples.lean) 与 [Sizes.lean](lean/WordBases/Sizes.lean)。无长度条件，模筛在内核中归约 |
| 四词 130 组互异且都有效 | [Four.lean](lean/WordBases/Four.lean)，包括无序去重 |
| 四词等权至少 21 组 | [Levels.lean](lean/WordBases/Levels.lean)、[Count.lean](lean/WordBases/Count.lean) 的 `level4Sets_card` 和 `level4Sets_subset`，无计算前提 |
| 四词等权至多 21 组 | Lean 证明 `Large.finiteCheck = true` 蕴含完整性。布尔条件由 [CheckCensus.lean](lean/CheckCensus.lean) 另行执行。C++ 和 Rust 各自重算并逐行对照 |
| 五词起等权无穷族和多个独立参数 | [Affine](lean/WordBases/Affine.lean)、[Cap](lean/WordBases/Cap.lean)、[Uniform](lean/WordBases/Uniform.lean)、[Join](lean/WordBases/Join.lean)，无计算前提 |
| 四词允许不同权重时的有限性、长度上限及剩余方程 | 论文第 3、6、7、10 至 13 页和 [有限核验程序](checks/verify.py)，部分使用已发表的数论定理，未全部形式化 |

权重判定、解数分类、卡塔兰与斐波那契计数、单行替换和前七组的长度界均不需要四词枚举前提。第 16 至 18 页及第 22、25 页的增长与方向分析、第 21 页的同时替换、多区间同时插入、分阶覆盖统计和第 29 至 30 页的概率论证使用了 Lean 之外的推导。第 19 页的词尾计数公式 $A(b)$ 已由 Lean 核验。

四词等权的逻辑链在 [Census](lean/WordBases/Census.lean)、[Residue](lean/WordBases/Residue.lean)、[Transfer](lean/WordBases/Transfer.lean)、[Certificate](lean/WordBases/Certificate.lean) 中。内核检查所有任意长输入如何投到有限类，以及 16 类尚有自由零串的余数为什么无解。余下 21 类与名单匹配。有限枚举的执行结果保存在 [lean-census.log](evidence/lean-census.log)。整条证明没有通过引入自定义公理来消去这个计算前提。

[六路重放日志](evidence/replay.log) 涵盖 913 个模块和 5,332 条具名定理，含原项目 835 条和 WordBases 的 4,497 条。审计文件逐项列出 3,741 组类型检查和公理报告。审计对全项目检查占位、公理及不安全声明。导出的公理仅有 `propext`、`Classical.choice`、`Quot.sound`。六个程序来自同一份 Lean 发行包，不能当作六份独立的人工审稿。另有 [fresh 重放](evidence/fresh.log)。

## 如何复算

在完整研究包解压后的根目录运行 `python -B checks/integrity.py`，可用标准库核对[清单](SHA256SUMS.txt)中每个文件的 SHA-256。这个检查只检验列出的文件，不证明发布者身份。然后运行以下三十八项复核。

```sh
python -B checks/verify.py
python -B checks/test_evidence.py
python -B checks/growth.py
python -B checks/profiles.py
python -B checks/thresholds.py
python -B checks/directions.py
python -B checks/packing.py
python -B checks/top_three.py
python -B checks/short_pieces.py
python -B checks/seven.py
python -B checks/eight.py
python -B checks/boundary.py
python -B checks/odd_paths.py
python -B checks/short_words.py
python -B checks/single.py
python -B checks/few.py
python -B checks/three.py
python -B checks/slots.py
python -B checks/nine.py
python -B checks/fixed.py
python -B checks/fixed_again.py
python -B checks/fixed_counts.py
python -B checks/paths.py
python -B checks/interpolation.py
python -B checks/shift.py
python -B checks/shift_raw.py
python -B checks/shift_threshold.py
python -B checks/shift_counts.py
python -B checks/golden.py
python -B checks/sparse.py
python -B checks/concentration.py
python -B checks/marked.py
python -B checks/marked_threshold.py
python -B checks/finite_tilt.py
python -B checks/spacing.py
python -B checks/spacing_certificates.py
python -B checks/sparse_ends.py
python -B checks/support_switches.py
python -B checks/transition_shift.py
python -B checks/four_sites.py
python -B checks/gap_switches.py
python -B checks/early_frequency.py
python -B checks/cubic_switches.py
python -B checks/two_grid_points.py
python -B checks/count_prediction.py
```

第一条读取保存的 209 条带符号记录，并重算 79 个非孤立类的多项式、560 次整除性提升和有理数间距证书。它还从原始排列定义重算 420 个矩阵元素，检验 146 个行列式。第二条检查反例输入、数据与页面一致性、排列计数和截断坐标。第三条检查前缀与六词构造，第四条独立生成并核对权重排列、标准解与替换组合。第五条从三词名单重新构造[每种权重下的示例](evidence/thresholds.csv)，检查无序去重、长度上限和两种行列式。第六条检查 [47 份证书和末段统计](evidence/directions.log)，第七条复算[插入计数和增长率](evidence/packing.log)。第八条核对高度 5 的两套筛选和全部 195 组六词解。第九条复现五至九词短段名单。第十和第十一条复查周期、首轮、末轮和 Lean 名单，高度 8 另核对全部 256 份原始输出。第十二条核对长度分布、首项误差和网页统计。第十三条复核首个零串问题的前缀分类和固定行搜索。第十四条检验两个短词的条件与每词至多两个零的三行结论，第十五条核对[八行以内的单零目录](evidence/single-counts.csv)。

第十六、十七条分别复核[一解与两解](evidence/few.log)、[三解及缺位公式](evidence/three.log)。两者均可加 `--through 12` 扩展至十二行，后者共检验 [1,144,255 组见证](evidence/three-12.log)。第十八条用独立的分配顺序生成[48,337 组解](evidence/slots.log)，可与[离线验算测试](checks/test_few.cjs)逐个宽度比对摘要。

第十九条重建八行例子的[九组证书](evidence/fixed-nine.log)。第二十、二十一条分别用[差分](evidence/fixed-census.log)和[整系数多项式](evidence/fixed-again.log)核对完整分类。第二十二条复算[计数与三种坐标下的见证](evidence/fixed-counts.log)。第二十三条检查两层词集的[行列式分布](evidence/path-histogram.csv)、双向恢复及偏移反例。第二十四条对[整数点集](evidence/interpolation.csv)用最大子式的最大公因数核对直径判据。这组命令只用 Python 3.10 及以上版本的标准库。另有可选的[离线页面测试](checks/test_browser.cjs) 和 [测试结果](evidence/browser.json)，所需的 Playwright 环境见英文复现说明。

第二十五条重算[三重行证书与镜像构造](evidence/shift-certificate.log)。第二十六条重算[全部小型行列式](evidence/shift-raw.log)，加 `--quick` 可先看 $N+m\le9$ 的部分。第二十七条检查[同一宽度的构造](evidence/shift-threshold.log)。第二十八条核对[首次偏移的计数](evidence/shift-counts.log)和密度稿中的两种编码，默认逐条走访至宽度 16。另用 `python -B checks/shift_counts.py --native` 可编译 C++17 和 Rust 2021 两个程序，重新生成宽度 1 至 32 的全部分符号计数。

第二十九至三十一条依次复算[错位反射](evidence/golden.log)、[整数截止值与分带估计](evidence/sparse.log)和[局部集中与填充](evidence/concentration.log)。第三十二至三十五条复算[标记计数](evidence/marked.log)、[临界点不等式](evidence/marked-threshold.log)、[有限长度](evidence/finite-tilt.log)和[间距](evidence/spacing.log)。第三十六条把两张表逐行与 Lean 里的整数列表核对，再用单间距判据验证[区间与切换点](evidence/spacing-certificates.log)。第三十七条复核[端点截止值、奇数并列与反向区间](evidence/sparse-ends.log)。第三十八条验证[短纸带全区间表和换位界](evidence/support-switches.log)。第三十九条验证[提前量的数值区间、充分长度和边界贡献](evidence/transition-shift.log)。第四十条复核[四格得分、间距和前两次换位的误差界](evidence/four-sites.log)。第四十一条复核[间距切换、整数端点和区间计数](evidence/gap-switches.log)。第四十二条复核[提前换位频率、反查和分布](evidence/early-frequency.log)。第四十三条复核[三次方界、权重判据和稀疏向量得分](evidence/cubic-switches.log)。第四十四条复核[换位提前量、网格判定和例外反查](evidence/two-grid-points.log)。第四十五条复核[命中率、最小变差和取整周期](evidence/count-prediction.log)。用 `python -B checks/marked.py --native` 可从 C++17 重新生成至长度 10 的完整计数。346 项回归见[测试记录](evidence/tests.log)。

主读本的矩阵编辑器支持一至十二词，短段构造可按序号查看至二十词。完整浏览器测试逐个检查了 290,511 种可行权重排列和 5,928,784 组基础构造。用单行开关得到的 749,856 组已包含在内。前八阶的 21,488 组还通过了两种独立枚举的逐排列集合比对。两张以 `4 5 5` 结尾的六词表另增 12 组和 14 组。加入后，前八阶和前十二阶分别展示 21,514 组和 5,928,810 组。完整名单另逐组检验，其他权重下的构造数一般只是下界。短段构造与基础展示有重叠，另行检验，不能直接相加。 读本中短段的七种长度上限从一至九词逐号核查，其后至二十词抽检序号并核对每一档的总数。

[Lean 的直接遍历](lean/CheckProfiles.lean)逐阶列出可行排列及三类数量，另算乘积与补充构造。[计数结果](evidence/lean-profiles.csv)与 Python 的独立递推和浏览器核验的基础构造一致。1 至 12 词合计有 608 种排列解唯一、143 种恰好有 6 组解、289,760 种至少有 7 组。

从起点重做四词的两套有限筛选，需要 C++17 编译器和 Rust 2021 编译器。也可只选 `--cpp` 或 `--rust`，或追加 `--uniform-only` 只核验等权结论。

```sh
python -B checks/verify.py --cpp --rust
```

六词另用下列命令复算，包括高度 6 的补充结果。`--cpp` 在临时目录调用 `g++`。

```sh
python -B checks/top_three.py --cpp --height-six
```

从零复算高度 6、7 的全部 11 轮需要 `g++` 和 `rustc`。两个程序先后运行，各用 6 个工作线程，可调整 `--threads`。默认的 `seven.py` 快速检查跳过中间轮次。

```sh
python -B checks/seven.py --both --threads 6 --native
```

高度 8 的完整复算更久。下面命令把两种算法各分成 16 批，可在中断后复用本地完成的批次。要从头重算，请使用新目录。默认只读现成数据时不会重新穷举中间轮次。

```sh
python -B checks/eight.py --both --parts 16 --threads 8 --native --resume local-eight
```

每词至多一个零的整套枚举可运行下列命令。默认的 `single.py` 会校验全部记录，并用第三种算法穷举到六行。

```sh
python -B checks/single.py --both --native
```

Lean 使用 `lean/lean-toolchain` 和清单锁定的版本。从干净目录首次构建需要下载依赖，已安装依赖可复用。

```sh
cd lean
lake exe cache get
lake build
python -B replay.py --all
lake env leanchecker --fresh WordBases
lake env lean -DwarningAsError=true --run CheckProfiles.lean
lake env lean -s65536 -DwarningAsError=true --run CheckFortyTwo.lean > ../six-local.log
lake env lean -s65536 --run CheckCensus.lean > ../census-local.log
cd ..
python -B checks/top_three.py --lean six-local.log --cpp
python -B checks/verify.py --lean-log census-local.log --cpp --rust
```

最后一条应确认 Lean 的 37 条等权记录与两份外部枚举完全一致。脚本支持 UTF-8 和带字节序标记的 UTF-16 日志，兼容 Windows PowerShell 5.1 的重定向。

## 阅读与分享

- [换位提前量稿](notes/transition-shift.tex)由 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_motion.cjs` 可重新检查[读本](motion.html)的 326 个换位区间、4,812 组输入和 124 组长度界。见[浏览器记录](evidence/motion-browser.json)。
- [四格稿](notes/four-sites.tex)同样由 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_quartet.cjs` 核对[四格读本](quartet.html)的 2,412 组输入和 768 次换位求解。见[页面检查](evidence/quartet-browser.json)。
- [间距稿](notes/gap-switches.tex)沿用 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_gaps.cjs` 核对[间距读本](gaps.html)中的 4,096 个长度、24 行端点和 474 个并列点区间。见[页面检查](evidence/gaps-browser.json)。
- [频率稿](notes/early-frequency.tex)沿用 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_frequency.cjs` 比对[频率读本](frequency.html)中的 4,096 个长度、1,024 个序号和 17 个阈值。见[页面检查](evidence/frequency-browser.json)。
- [逐级换位稿](notes/cubic-switches.tex)沿用 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_cubic.cjs` 检查[三次方界读本](cubic.html)中的 4,096 个长度、262 个权重区间和 1,001 个滑块位置。见[页面记录](evidence/cubic-browser.json)。
- [两个网格点稿](notes/two-grid-points.tex)沿用 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_grid.cjs` 核对[离线读本](grid.html)的 4,096 次反查、261 个分界区间和 32,768 次网格判定。见[页面记录](evidence/grid-browser.json)。
- [预测稿](notes/count-prediction.tex)沿用 [compose_marked.py](notes/compose_marked.py) 排版。`node checks/test_predict.cjs` 核对[离线读本](predict.html)的 25 个长度、22 种修正、60 个阈值和 61 对周期冲突。见[页面记录](evidence/predict-browser.json)。
- [非零格数稿](notes/support-switches.tex)使用 [compose_marked.py](notes/compose_marked.py) 排版。运行 `node checks/test_switches.cjs` 可离线检查[页面](checks/test_switches.cjs)，包括 8,400 个权重、2,501 个缩放长度和 62 组长度界。见[浏览器记录](evidence/switches-browser.json)。
- [端点稿](notes/sparse-ends.tex)也用 [compose_marked.py](notes/compose_marked.py) 排版。运行 `node checks/test_ends.cjs` 可在断网模式[检查页面](checks/test_ends.cjs)，覆盖 1,377 个截止值、144 个反向区间、100 项并列和 13 种屏宽。见[离线记录](evidence/ends-browser.json)。

- [标记稿](notes/marked-cuts.tex)和[间距稿](notes/spacing-rates.tex)共用[排版脚本](notes/compose_marked.py)。[带权读本测试](checks/test_marked.cjs)和[离线记录](evidence/marked-browser.json)覆盖滑块的全部 1,901 个取值、3,802 次上下端点检验和 11,406 次最大值比值核对。
- [构造稿](notes/displaced-reflection.tex)、[截止稿](notes/light-cutoff.tex)和[集中估计稿](notes/pascal-concentration.tex)共用[排版脚本](notes/compose_golden.py)。[页面测试](checks/test_golden.cjs)与[离线记录](evidence/golden-browser.json)核对精确计数和拆分。

- 首次偏移的[分类稿](notes/first-arrivals.tex)、[密度稿](notes/arrival-density.tex)、[合成脚本](notes/compose_shift.py)和[离线页面测试](checks/test_shift.cjs)均附在包内。
- [插值证明](notes/interpolation.tex)、[相邻两层](notes/adjacent-layers.tex)和[合成脚本](notes/compose_path.py)。两篇稿子分别列有定理与 Lean 代码的对照。可从[离线页面检查](checks/test_path.cjs)复核网页计算。

- [三词数据](evidence/bases3.csv) 和 [四词数据](evidence/bases4.csv) 同时列出十进制、二进制及两种有符号行列式。空词用 `epsilon`。CSV 用纯文本方式打开可保留长数字。
- [最终 9 类](evidence/nine.csv) 和 [剩余方程的 34 项](evidence/remaining.csv) 可独立复核。[中文推导](notes/四词问题.md) 说明编码、消元和当前边界。
- [固定解数论文源稿](notes/fixed-multiplicity.tex)与[排版脚本](notes/compose_fixed.py)生成 22 页匿名稿。第 22 页说明 Lean 与外部计算各自覆盖的范围。
- [三解证明源稿](notes/three-solutions.tex)与[合成脚本](notes/compose_three.py)生成 12 页匿名稿。英文稿第 12 页列出相应的 Lean 定理名。
- [英文短文源稿](notes/one-or-two.tex)与[短文合成脚本](notes/compose_few.py)生成 8 页匿名稿，使用与主文相同的排版工具。
- [论文源稿](notes/word-bases.tex) 与 [PDF 合成脚本](notes/compose.py) 生成匿名审阅版。PDF 文末说明 AI 参与范围。完整代码包保留原有 [许可证及署名](lean/LICENSE)，如需匿名送审，仅使用单独 PDF。
- 本包供复现与审阅使用。没有向期刊、OEIS 或 MathOverflow 投稿，也没有对全球首创性作出结论。
