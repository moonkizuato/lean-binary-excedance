# 复核记录

2026 年 12 月 16 日在 Windows x86-64 本地复核了合并后的项目。Lean 固定为 [v4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)，mathlib 固定到 [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。依赖的精确版本均记录在 [lake-manifest.json](lake-manifest.json) 中。

## 公开复现

打开[验证工作流](https://github.com/moonkizuato/lean-binary-excedance/actions/workflows/verify.yml)，选择要检查的提交和 `verify` 作业。每次运行都在 GitHub 的 Ubuntu 环境中安装工具链、按实际导入拉取 mathlib 缓存，然后依次构建、检查公理、导出并重放证明、运行四组数值核对。[工作流配置](.github/workflows/verify.yml)只申请仓库内容的读取权限。检验 OEIS 数据表需要另行获取文件，未包含在自动运行中。

## Lean 验证

| 检查 | 实测结果 |
|---|---|
| `lake build` | 项目构建成功 |
| `lake env lean -DwarningAsError=true Audit.lean` | 155 个主要定理的类型与公理报告成功输出 |
| `python audit_environment.py` | 对照编译后的模块和源码，匹配 779 个公开声明、56 个私有引理 |
| `lake env leanchecker --fresh --verbose SequenceProofs` | 从空内核环境重放，退出码 0 |
| `lake env leanchecker --fresh --verbose Sharp` | 从空内核环境重放，退出码 0 |
| `python replay.py --all` | 835 个定理声明（含引理）逐一在导出中找到。导出包含完整传递依赖，6 个程序全部接受 |

导出检查使用 Lean 工具链自带的 `leanchecker`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin`、`con-leche` 和 `con-ron`。这些程序共享同一份输入。它们的声明计数口径不同，验收依据为退出码、导出定理名单和公理名单。检查脚本不会将一次数值测试当作定理证明。

导出中仅有 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。源文件未使用 `sorry`、`admit`、`native_decide` 或自设公理。代码里的 `decide` 只用于有限的基础等式和不等式，均由内核规约。

**Windows 复核说明**　在首版开发期间，直接在单个进程中按模块前缀运行默认批量重放时，本机的 `leanchecker` 曾以 `0xC0000005` 退出。该次运行不计入通过项。随后逐模块、全新环境及完整导出三条路径均已成功。可按下面的命令复核。

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose SequenceProofs
lake env leanchecker --fresh --verbose Sharp
python replay.py --all
python audit_environment.py
python verify.py
python verify_extensions.py
python verify_gram.py
python verify_gram_cycles.py
```

普通构建与 `Audit.lean` 只需要项目的 Lean 和 Lake 依赖。导出复核与交叉测试需要 Python 3.10 或更高版本。`replay.py` 在临时目录生成导出，检查结束后清理临时目录。若本地工具链不包含全部额外检查器，可以省略 `--all`，只用 Lean 内核复核。

本机复核使用独立目录，复用固定版本的依赖，开始时没有本项目的编译产物。导出检查要求列出的定理全部出现。六个程序验证同一份导出，它们之间共享部分实现和输入约定。

[audit_environment.py](audit_environment.py) 从编译后的环境列出全部 88 个证明模块和 2 个汇总入口，通过 `Lean.privateToUserName?` 将私有引理的内部名字映射回源码，并用 `Lean.collectAxioms` 检查依赖。`Audit.lean` 另对 155 个主要结论逐一执行 `#check` 和 `#print axioms`。835 个声明都在编译环境中找到了对应证明，其中 6 个不依赖任何公理，其余 829 个只用到上述三项标准公理中的全部或一部分。计数不含编译器自动产生的等式及辅助证明。835 是两个库的声明总数，含证明途中使用的引理，其中 `SequenceProofs` 有 714 个，`Sharp` 有 121 个。脚本还检查项目声明的类型，以及定理、定义和不透明常量的主体与公理依赖。`replay.py` 使用完整的内核名称，包括所有私有引理。旧库中的 `width_independent`、`Mirror.gap_factorial`、`Mirror.gap_two_iff` 和新库中的 `Sharp.factorial_tail` 都是本次导出的显式入口。

## 独立数值核对

[verify.py](verify.py) 采用从 1 开始的排列位置独立编码，检查位序、偏移、边界和符号。它还直接用分数做高斯消元求解原线性方程组。数值计算范围如下。

| 检查对象 | 范围 |
|---|---|
| 排列逐个枚举 | 1 到 10 个元素，共 4,037,913 个排列。分别比较每个精确越位集合和允许集合 |
| 二项式变换及逆式 | `0 ≤ n < 512`，直接计算二项式系数后再取模 |
| 零位递推与右边界 | `1 ≤ n < 16384` |
| A379817 插值系统 | `0 ≤ k ≤ 12`，另含全一数行和越界列 |
| A373183 第 9 条 | `0 ≤ k < 256`，`0 ≤ m < 8`，包括零列和右侧越界列 |
| A373183 第 5 条的修正式与充要条件 | 24,192 组固定宽度后缀参数。另对两族反例各算到 `k = 18` |
| 棋盘路径 | 1 至 9 格的 409,113 条访问顺序，按向右移动的出发格分类 |
| A329369 第 1、7 条 | 压缩乘积验证到 1,023，按位数汇总的欧拉数表验证到宽度 13 |
| A358612 与 A373183 第 7、8 条 | 0 到 1,023 行，检查原始整除递推、末项及带符号系数 |
| A329369 第 5 条及化简 | 原系数和化简系数在 `2 ≤ n ≤ 18, 1 ≤ p < n` 逐项比较。化简式核对 1,026 组参数，含两个端点。另在 `1 ≤ n ≤ 12` 直接按 MathOverflow 原递推交叉核验 |
| A373183 第 1、3 条和 A329369 第 8 条 | 核对 1 至 4,095 的分段递推及 2,592 组三重和 |
| A329369 第 10 条 | 0 到 4,095 行，独立构造稀疏多项式并核对所有幂次与系数 |

### 拼接、标记系数和 A380971

[verify_extensions.py](verify_extensions.py) 用原方程组、原多项式和有理数双重和交叉检查公式。下表统计有限计算，定理本身由 Lean 对一般参数证明。

| 验证对象 | 范围与结果 |
|---|---|
| A379817 插值解 | $0\le n<512$，$0\le k\le9$。有理数消元得到 5,120 个表项，全部与数位递推一致 |
| 拼接、行列式、下界及取等情况 | $0\le x,y<512$ 的 262,144 个有序对，其中 4,096 对另外展开全部二阶子式 |
| 归一化与列总和 | 65,536 个输入归一化后互不相同。检查 458,753 个相邻三元组的加权严格不等式，列和查到宽度 16 |
| A329369 第 10 条 | 32,767 个多项式，458,753 个前后缀切分，180,241 个非零系数三元组。出现 434 次并列峰值 |
| 固定前缀 | 对 $1\le q\le127$、$0\le w\le8$ 的 1,143 组参数枚举全部后缀，检查系数和、最大公约数及达到该值的后缀 |
| 第一条原式与修正 | $0\le k<4096$、$0\le m\le8$，共 36,864 组。另对全一数参照式检查 475 组 |
| 第二条原式与修正 | 对 $1\le n\le16$、$0\le k<n$ 的全部 136 组参数，和 A380179 原始双重和比较 |

**固定最大权的 Gram 行列式。** [消元程序](verify_gram.py)用相邻交换及边界删位来计数，再用 Bareiss 算法求行列式。[循环展开程序](verify_gram_cycles.py)对指定位置越位的计数作子集反演，再按包含最大下标的循环划分置换求行列式。两份程序各自计算取等判据，均可加 `--quick` 缩小范围。

| 核对内容 | 2026 年 12 月 16 日的本地结果 |
|---|---|
| 直接枚举与越位集合计数 | 每份程序都核对 1 至 9 个元素上的 409,113 个排列 |
| 长度至多 5 的 32 个规范词中，大小 2 至 6 的全部子集 | 各自核对 1,148,984 组，零值 908,155 组，正值 240,829 组 |
| 各自参数下达到最小正值的词族 | 两种方法均找到 1,340 组，每组都核对了取等的充要条件 |
| 正权恢复的特例 | 对 $q=0,1/2,1,2$ 各检查 4,096 个规范词的归一化行和末位判别 |
| 较大参数 | 消元程序核对到阶数 9、最大权 14 的构造族，并测试固定种子的 4,000 组输入 |

任意阶数和任意词长的结论见 [Sharp 证明笔记](SHARP.md)。有限核对是复现证据的一部分，未用作 Lean 证明的前提。

## OEIS 原始数据

另用 [OEIS Foundation 的公开数据导出](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7) 核对了 15 张表的 33,558 项。三个长表按该版本 Git LFS 指针中的 SHA-256 校验，另十二个序列、三角表或方表按各条目的展示顺序展开。原始表格不随代码分发。

| 文件 | 对照项数 |
|---|---:|
| [b284005.txt](https://oeis.org/A284005/b284005.txt) | 8,192 |
| [b329369.txt](https://oeis.org/A329369/b329369.txt) | 8,192 |
| [b341392.txt](https://oeis.org/A341392/b341392.txt) | 16,385 |
| [A357990.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A357/A357990.seq) | 76 |
| [A379817.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A379/A379817.seq) | 74 |
| [A373183.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A373/A373183.seq) | 82 |
| [A358612.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A358/A358612.seq) | 76 |
| [A008292.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A008/A008292.seq) | 55 |
| [A173018.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A173/A173018.seq) | 66 |
| [A062253.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A062/A062253.seq) | 55 |
| [A062254.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A062/A062254.seq) | 45 |
| [A062255.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A062/A062255.seq) | 45 |
| [A380944.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380944.seq) | 78 |
| [A380971.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380971.seq) | 82 |
| [A380179.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A380/A380179.seq) | 55 |

复核前 12 行用 `python verify.py --tables 路径`。目录须包含三个长表，可以同时放入前九个 `.seq` 文件。复核最后 3 行用 `python verify_extensions.py --tables 路径`，目录须包含 A380944、A380971、A380179 三个 `.seq` 文件。长表的校验值固定在脚本里。两个脚本默认均不联网，省略 `--tables` 时只运行独立计算。

内核复核说明形式化语句有证据。它不能自行判定自然语言题意是否翻译准确，也不能证明此前无人给出相同结果。建议审阅者从 [Audit.lean](Audit.lean) 的实际类型、[证明笔记](PROOFS.md) 的原文对照和 [Boundary.lean](SequenceProofs/Boundary.lean) 的边界处理开始。
