# 一次额外动态规划如何精确求最坏后悔值

[Packing.lean](Packing.lean) 引用 [IsolatedGain.lean](../isolation_lean/IsolatedGain.lean) 的宽度至多三项区间模型。对手和被比较的候选共用同一份文档。长度为 $n$，位置编号从 0 起。选择受数量上限 $k$ 和非负整数费用上限 $b$ 约束。

## 1. 带符号奖励表为何有效

规范基准的单点、相邻对和同心三元组权重分别为 $s_i,d_i,t_i$。对任意仅在文档内点非零的奖金 $z_i$，构造新表

$$
s'_i=s_i+z_i,\qquad
d'_i=d_i-z_i-z_{i+1},\qquad
t'_i=t_i+z_i.
$$

此处只把表当作打分函数。相邻对系数允许为负。令 $L(Y)$ 为原表上被完整覆盖的区间权重之和，$I(Y)$ 为孤立选中位置集。`signed_score` 对任意候选 $Y$ 证明

$$
\operatorname{score}_{w'}(Y)=L(Y)+\sum_{i\in I(Y)}z_i.
$$

若基准权重和奖金非负，完整得分非负。更重要的是，`score_eq_prefix` 和 `prefix_eq_cut` 将按右端点累计的第 $m$ 个前缀分数，写成在整张表中只选择 $m$ 之前位置的完整得分。因此 `signed_prefix_nonneg` 对所有 $0\le m\le n$ 都成立。这解释了为什么在这种变换得到的表上，可以使用负值作为不可达标记。对任意其他带符号表，该标记未必安全。

## 2. 单次额外求解

给定参考候选 $X$，对每个内点取

$$
z_i=\min(d_{i-1},d_i)\,\mathbf 1\{i\notin I(X)\}.
$$

在上述新表上求一次约束最大化，得到最优替代者 $Y^*$。`one_pass`、`regret_eq` 和 `packed_regret` 证明

$$
\max_{Y,W}\bigl(\operatorname{score}_{W}(Y)-\operatorname{score}_{W}(X)\bigr)
=\operatorname{score}_{w'}(Y^*)-L(X).
$$

$W$ 遍历文内长度至多三项、非负且与基准有相同起点和终点总权重的全部合法表，$Y$ 遍历允许候选。`packed_regret` 还给出一张真实合法表，在同一个 $Y^*$ 上达到右侧。它允许用带负系数的表寻找最坏对手，同时保留分差可实现性的保证。若起始表尚未规范化，先按 [规范化证明](../isolation_lean/README.md) 处理。

## 3. 强制若干位置成为孤立点

给定有限内点集合 $T$，每个位置获得同样的奖金 $p$，取 $p$ 严格大于原表全部区间权重之和。其余位置奖金为零。由 `forced_score`，新分数为 $L(Y)+p\,|I(Y)\cap T|$。若候选漏掉任何一个强制点，其新得分严格小于 $p|T|$。能满足全部强制要求的候选至少得到 $p|T|$。

`force_threshold`、`forced_solver` 和 `packed_forced` 由此得到可实施的判据。一次最大化后，最优值低于阈值说明约束无解。达到阈值时，返回候选满足全部强制要求，并且在这些候选中具有最大原表得分。该结论涵盖 $T$ 为空以及相邻要求相互冲突的情形。

## 4. 三种尾长状态的递推

每一层按已选数量、累计费用和连续选中尾长分组。尾长取 0、1、2，其中 2 表示至少两项。处理位置 $i$ 时有两种动作。

- 跳过时，原分数、数量和费用保持不变，尾长重置为 0。
- 选择时，数量加一，费用增加该位置的费用，尾长加一后截断至 2。新得分增加单点权重。旧尾长至少为 1 时，再计入终点为 $i$ 的相邻对。旧尾长为 2 时，再计入终点为 $i$ 的三元组。

过滤超预算状态后，每个相同状态保留最高分。`observed_next` 证明转移与实际选择逐项打分相同。`layer_reachable` 证明每个保留状态都确实对应合法前缀。`layer_dominates` 证明所有合法前缀都能在同状态找到分数不低的保留项。`state_optimal` 和 `dynamic_max` 分别给出逐状态和整层最优性。`packed_max` 将结果限制回文内位置。

这一递推证明允许任意带符号权重。在 Lean 中，无法到达的状态以集合中没有相应记录来表示。`layer_nonneg` 对前述非负奖金变换额外证明每个保留项都非负。本模块没有验证 Python、NumPy、Numba、数组回溯、整数溢出控制、特定运行时间或整棵分支搜索的程序控制流。

## 5. 从项目主目录统一重放七个模块

需要 Python 3.10 或更新版、Lean 4.36.0、leanchecker 和同版本已编译 Mathlib。本机 Mathlib 源码检出版本是 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。令 `$proofEnv` 指向实际工具目录。`path.txt` 是一行本机的 LEAN_PATH，列出 Mathlib 和依赖的已编译库路径，采用本机路径分隔符。更换机器时需使用目标机器的有效路径。

~~~powershell
python -B -X utf8 next/packing_lean/verify_all.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log next/packing_lean/verified_all.txt
~~~

若可直接运行 `lean`、`leanchecker` 且已设置 `LEAN_PATH`，可在项目主目录简写为

~~~powershell
python -B -X utf8 next/packing_lean/verify_all.py
~~~

仅复核最后一批时，将 `verify_all.py` 替换为 `verify.py`。若记录输出，单模块日志使用 `next/packing_lean/verified.txt`。复制工作目录时保留七个同级文件夹和内部目录关系。`PathBudget` 依赖 `VisibleRoof`，`Packing` 依赖 `IsolatedGain`。其余五个模块只需 Lean 与 Mathlib。

| 源码 | 本模块 theorem 声明 | 另检双射定义 |
|---|---:|---:|
| [IntervalCode](../interval_lean/IntervalCode.lean) | 24 | 0 |
| [VisibleRoof](../roof_lean/VisibleRoof.lean) | 42 | 2 |
| [PathBudget](../path_lean/PathBudget.lean) | 32 | 0 |
| [RankCoupling](../coupling_lean/RankCoupling.lean) | 32 | 0 |
| [IsolatedGain](../isolation_lean/IsolatedGain.lean) | 38 | 0 |
| [RegretBranch](../regret_lean/RegretBranch.lean) | 28 | 0 |
| [Packing](Packing.lean) | 40 | 0 |
| **按完整声明名计数** | **236** | **2** |

[verify_all.py](verify_all.py) 校验统一为 LF 换行后的源码 SHA-256，在同一个新临时目录依次编译，核对每个声明的公理报告，分别用 leanchecker 重放各模块。允许 `propext`、`Classical.choice`、`Quot.sound` 和无需公理的声明。统一日志见 [verified_all.txt](verified_all.txt)。逐条报告见各目录的 `verified.txt`，例如[本模块及其依赖](verified.txt)。

236 只统计不同完整名称的 theorem 声明，依赖重复重放不会重复计入。其中包括辅助证明和跨模块采用相同论证的连续段引理。两项双射是 `VisibleRoof.profileEquiv` 与 `VisibleRoof.boundedEquiv`。238 是检查的声明数，不能由此推断新定理或新科研贡献数量。
