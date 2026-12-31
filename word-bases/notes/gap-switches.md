# 四格不变，赢家会换多少次？

[打开离线读本](../gaps.html) · [24 页英文审阅稿](../output/pdf/gap-switches.pdf) · [Lean 入口](../lean/WordBases/FoldOrbitTheorem.lean) · [整数复算](../checks/gap_switches.py) · [复现指南](REPLICATION.md)

两条纸带各有 $n$ 格。每条切为若干非空段，每段选一格写入段长，其余位置写零。把两行逐格相加。用 $H$ 表示两行的总段数，每对有序排法贡献 $z^H$。把得到同一向量的所有贡献加起来，得分最高的向量就叫赢家。

[前一稿](four-sites.md)已经知道，随着权重 $z$ 增大，最优向量会从三格非零变为四格非零。这个分界叫第二次换位，记为 $\tau$。这一稿继续问，固定四格之后，写入的位置和数字还会怎样变化？

## 从 20 次变化看起

打开读本，默认的长度是 $10^{12}+1$。在下面的整个窗口中，四格赢家都由外间距 $k$ 确定。记 $N=n-1$，格号从零算起。

| 位置 | $0$ | $k$ | $N-k$ | $N$ |
|---|---:|---:|---:|---:|
| 写入的数 | $k$ | $n-k$ | $n-k$ | $k$ |

第一次变化时，外间距为 $333\,333\,076\,733$ 和 $333\,333\,076\,734$ 的两个向量同时获胜。权重继续增大，后一个独占最高分，直到下一次并列。每次变化，两个内部位置各向中间靠一格，两个外部数字各增加一，两个内部数字各减少一。

按下“末次”，可以看到外间距变到 $333\,333\,076\,753$。这段区间里共发生 20 次变化，21 个不同的四格向量都各自单独赢过。把长度改成 $10^{12}$，变化只剩 19 次。少掉的那一次，就在真实换位点和理论预测点之间。

## 定理的范围

令 $X=Nz^2$。以下分类使用

$$
0<z\le10^{-4},\qquad 6.749\le X\le6.751.
$$

当 $n\ge675\,000\,001$，第二次换位发生在 $6.749<N\tau^2<6.75$。在 $\tau$ 处只有一个四格向量能赢。三格赢家有一个或两个，所以此处[赢家总数](../lean/WordBases/FoldOrbitCount.lean)在奇数长度时为二，偶数长度时为三。此后在上面的窗口内，所有赢家都有四个非零位置。读本在 $X=6.751$ 或 $z=1/10000$ 处停止，取先到达者。只有从 $n=675\,100\,001$ 起才能走完整个上半区间。

### 一次比较选出所有四格赢家

设 $r=1/z$，$M=n-3+4r$，取正根并定义

$$
Y=\frac{\sqrt{M^2+3(4r^2-1)}-M}{3},\qquad
\delta=\frac{1-Y}{2},\qquad
B(z)=\frac{n-2r}{3}-\delta .
$$

只要有四格向量能赢，[全部四格赢家](../lean/WordBases/FoldOrbitSelect.lean)的外间距正好是闭区间 $[B(z),B(z)+1]$ 内的整数。整个窗口内 $0.3518<\delta<0.3519$。因此 $(n-2r)/3$ 的小数部分即使只有 $0.4$，也应当进一格。

$B$ 连续且严格递增。设 $x<y$ 在窗口内，且 $x$ 处已有四格赢家。在开区间 $(x,y)$ 内，[变化总数](../lean/WordBases/FoldOrbitSchedule.lean)和[先后获胜的向量数](../lean/WordBases/FoldOrbitVisits.lean)分别是

$$
J=\lceil B(y)\rceil-\lfloor B(x)\rfloor-1,\qquad J+1.
$$

端点即使恰好并列，也不把这次并列计入 $J$。每个 $B(x)<a<B(y)$ 的整数对应一次变化。令 $b=N-2a$，$h=b-2a$，$C=(2a-1)b-2a^2$，$D=4h^2+6C$，则[并列权重](../lean/WordBases/FoldOrbitExplicit.lean)为

$$
z_a=\frac{6}{\sqrt D+2h}.
$$

在此处，恰好只有外间距为 $a$ 和 $a+1$ 的两个向量能赢。[权重及其平方](../lean/WordBases/FoldOrbitSquare.lean)都不是有理数。任取两个这样的标签 $a<c$，有

$$
0<\frac1{z_a}-\frac1{z_c}-\frac32(c-a)<\frac3{20000}.
$$

这是整个跨度的误差上界，中间隔多少次都适用。

### 长度增长时的变化次数

固定 $6.75\le u<v\le6.751$。令 $J_n$ 为 $u<X<v$ 内的变化次数。从 $n=675\,100\,001$ 起，[平方根估计](../lean/WordBases/FoldOrbitScale.lean)给出

$$
-1.0001 < J_n-\frac{2\sqrt{n-1}}{3}
\left(\frac1{\sqrt u}-\frac1{\sqrt v}\right)<1.
$$

因此对任意事先给定的次数，纸带充分长时都能超过它，同时让赢家的非零格数始终保持为四。[极限与无界性](../lean/WordBases/FoldOrbitLimit.lean)均已形式化。

## 两次整数平方根就能找出真实间距

令 $s=\sqrt{27/(4N)}$，它是依据极限预测的权重。在真实换位点 $\tau$ 和预测点 $s$，四格赢家都唯一。只须计算

$$
d_\tau=\left\lfloor\frac{89+\sqrt{1728n+4465}}{54}\right\rfloor,\qquad
d_s=\left\lfloor\frac{57+\sqrt{1728n+1305}}{54}\right\rfloor,\qquad
k_e=\left\lfloor\frac{n+2-d_e}{3}\right\rfloor.
$$

两处平方根都可先向下取整，再用整数除法。[端点公式](../lean/WordBases/FoldOrbitInteger.lean)消除了先求出 $\tau$ 的需要。

在 $(\tau,s)$ 内，变化次数恰好为 $k_s-k_\tau$，只可能是零或一。出现一次的充要条件是存在唯一非负整数 $d$，使 $d\equiv n\pmod 3$ 且

$$
27d^2-89d+31<16n\le27d^2-57d+17 .
$$

这是可直接核对的[整数判据](../lean/WordBases/FoldOrbitBlocks.lean)。两类情形都能[无限次出现](../lean/WordBases/FoldOrbitFamilies.lean)。当 $m\ge1667$ 为整数时，$n=243m^2+1$ 一次也不变，$n=243m^2-18m+1$ 则恰变一次。

## 怎样复查一个并列点

取 $n=675\,054\,001$。[舍入反例](../lean/WordBases/FoldOrbitTrap.lean)和[并列点区间](../lean/WordBases/FoldOrbitExample.lean)已从上版的整数程序例子补成 Lean 证明。按下“提前一次”，查看 $a=225\,011\,333$ 的精确权重。它严格位于

$$
(0.0000999952781003324042211893,\ 0.0000999952781003324042211894).
$$

```text
python -B checks/gap_switches.py
python -B checks/gap_switches.py --length 1000000000001
python -B checks/gap_switches.py --arc 1000000000001 6.75 6.751
python -B checks/gap_switches.py --move 675054001 225011333
node checks/test_gaps.cjs
```

[24 组端点数据](../evidence/gap-switches.csv)和[复算记录](../evidence/gap-switches.log)用于核对计算。程序支持到 $10^{200}$，这个上限只用于控制输入长度。参数范围内的定理由 Lean 直接证明，数值例子另行核查。英文稿末页披露 AI 辅助范围。本文没有主张全球首创或已通过独立同行评审。
