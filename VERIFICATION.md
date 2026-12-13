# 复核记录

2026 年 12 月 13 日在 Windows x86-64 本地核验。Lean 固定为 [v4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)，mathlib 固定到 [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。依赖的精确版本均记录在 [lake-manifest.json](lake-manifest.json) 中。

## Lean 验证

| 检查 | 实测结果 |
|---|---|
| `lake build` | 项目构建成功 |
| `lake env lean -DwarningAsError=true Audit.lean` | 29 个主要定理的类型与公理报告成功输出 |
| `lake env leanchecker --fresh --verbose SequenceProofs` | 从空内核环境重放，退出码 0 |
| 逐模块运行 `lake env leanchecker --verbose SequenceProofs.模块名` | 21 个模块都返回 0 |
| `python replay.py --all` | 228 个定理逐一在导出中找到。导出包含完整传递依赖，6 个程序全部接受 |

导出检查使用 Lean 工具链自带的 `leanchecker`、`leanchecker-paranoid`、`lean4lean`、`nanoda_bin`、`con-leche` 和 `con-ron`。这些程序共享同一份输入。它们的声明计数口径不同，验收依据为退出码、导出定理名单和公理名单。检查脚本不会将一次数值测试当作定理证明。

导出中仅有 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理。源文件未使用 `sorry`、`admit`、`native_decide` 或自设公理。代码里的 `decide` 只用于有限的基础等式和不等式，均由内核规约。

**Windows 复核说明**　直接在单个进程中按模块前缀运行默认批量重放时，本机的 `leanchecker` 曾以 `0xC0000005` 退出。该次运行不计入通过项。随后逐模块、全新环境及完整导出三条路径均已成功。可按下面的命令复核。

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh --verbose SequenceProofs
python replay.py --all
python verify.py
```

普通构建与 `Audit.lean` 只需要项目的 Lean 和 Lake 依赖。导出复核与交叉测试需要 Python 3.10 或更高版本。`replay.py` 在临时目录生成导出，检查结束后清理临时目录。若本地工具链不包含全部额外检查器，可以省略 `--all`，只用 Lean 内核复核。

## 独立数值核对

[verify.py](verify.py) 采用从 1 开始的排列位置独立编码，检查位序、偏移、边界和符号。它还直接用分数做高斯消元求解原线性方程组。数值计算范围如下。

| 检查对象 | 范围 |
|---|---|
| 排列逐个枚举 | 1 到 10 个元素，共 4,037,913 个排列。分别比较每个精确越位集合和允许集合 |
| 二项式变换及逆式 | `0 ≤ n < 512`，直接计算二项式系数后再取模 |
| 零位递推与右边界 | `1 ≤ n < 16384` |
| A379817 插值系统 | `0 ≤ k ≤ 12`，另含全一数行和越界列 |
| A373183 第 9 条 | `0 ≤ k < 256`，`0 ≤ m < 8`，包括零列和右侧越界列 |
| 第 5 条的修正式与充要条件 | 24,192 组固定宽度后缀参数。另对两族反例各算到 `k = 18` |

## OEIS 原始数据

另用 [OEIS Foundation 的公开数据导出](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7) 核对了 33,001 项。三个长表按该版本 Git LFS 指针中的 SHA-256 校验，另三个三角表或方表按各条目的展示顺序展开。原始表格不随代码分发。

| 文件 | 对照项数 |
|---|---:|
| [b284005.txt](https://oeis.org/A284005/b284005.txt) | 8,192 |
| [b329369.txt](https://oeis.org/A329369/b329369.txt) | 8,192 |
| [b341392.txt](https://oeis.org/A341392/b341392.txt) | 16,385 |
| [A357990.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A357/A357990.seq) | 76 |
| [A379817.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A379/A379817.seq) | 74 |
| [A373183.seq](https://github.com/oeis/oeisdata/blob/a127d46de33c653c365bc87c6eea87620fd4dba7/seq/A373/A373183.seq) | 82 |

如已有对照数据，可用 `python verify.py --tables 路径`。该目录须包含三个长表，可选放入三个同名 `.seq` 文件。长表的校验值固定在脚本里，若 OEIS 更新数据，请先检查版本。默认执行 `python verify.py` 不联网。

内核复核说明形式化语句有证据。它不能自行判定自然语言题意是否翻译准确，也不能证明此前无人给出相同结果。建议审阅者从 [Audit.lean](Audit.lean) 的实际类型、[证明笔记](PROOFS.md) 的原文对照和 [Boundary.lean](SequenceProofs/Boundary.lean) 的边界处理开始。
