# 证据区间最多三项时，两份候选的得分差能变多少

[IsolatedGain.lean](IsolatedGain.lean) 考察一篇长度为 $n$ 的文档，位置编号 $0,\ldots,n-1$。未知量为非负的单点、相邻对和连续三元组权重。每个区间只有在完整落入候选集合时才贡献其权重。我们固定所有起点和终点的总权重，允许区间配对改变，求两候选完整覆盖分差的精确上下界。

## 先把任意合法权重化为唯一基准

令 $s_i$ 为单点 $i$ 的权重，$d_i$ 为相邻对 $[i,i+1]$ 的权重，$t_i$ 为三元组 $[i-1,i+1]$ 的权重。文外区间权重均为零。用 $q_i=\min(s_i,t_i)$ 同时减少单点和同心三元组的权重，给左右两条相邻对各增加 $q_i$。每个位置的起点及终点总权重都保持不变，且新基准逐点满足 $s_i=0$ 或 $t_i=0$。

`normalize_nonneg`、`normalize_inside`、`normalize_canonical` 和 `normalize_same` 证明这一构造合法，且同一对端点边际下的任意合法权重都会给出同一规范基准。

从规范基准出发，所有保留边际的合法配对恰好对应以下扰动，且一一对应。

$$
s'_i=s_i+z_i,\quad d'_i=d_i-z_i-z_{i+1},\quad t'_i=t_i+z_i,
\qquad z_i\ge0,\quad z_i+z_{i+1}\le d_i.
$$

`crossing_diff` 考察跨过 $i$ 与 $i+1$ 之间切口的总质量 $d_i+t_i+t_{i+1}$。相邻切口之差是该位置的起点质量减终点质量。文档外的切口质量为零，故同边际就有所有切口质量相等。再代回端点方程可得单点和同心三元组的增量相同。基准中二者至少一个为零，故增量非负。`compatible_iff` 证明了完整的双向结论及唯一性。

## 只有孤立点引起分差变化

定义 $I(X)=\{i:i\in X,\ i-1\notin X,\ i+1\notin X\}$。令 $x_i$ 为位置是否在候选 $X$ 中的零一标记。将局部变动按相邻对重新汇总，位置 $i$ 对分数变化的贡献为

$$
z_i x_i(1-x_{i-1})(1-x_{i+1}).
$$

`isolated_identity` 给出零一代数恒等式，`row_change` 和 `score_change` 证明逐项求和时相邻行的边界项抵消，文档两端剩余项为零。

令 $L(X)$ 为规范基准上的完整覆盖分数，$\delta_i=\min(d_{i-1},d_i)$。定义

$$
D(X,Y)=\sum_{i\in I(X)\setminus I(Y)}\delta_i.
$$

则对所有同边际合法配对 $W$，

$$
L(X)-L(Y)-D(Y,X)
\ \le\ \operatorname{score}_W(X)-\operatorname{score}_W(Y)
\ \le\ L(X)-L(Y)+D(X,Y).
$$

**两端均可达到。** 要取上界，在 $I(X)\setminus I(Y)$ 内置 $z_i=\delta_i$，其余位置置零。同一候选的孤立点互不相邻，所以两侧相邻对的限制能同时满足。交换候选即可取下界。`best_feasible`、`gap_bounds`、`gap_maximum` 和 `gap_minimum` 证明这些结论。`guaranteed_iff` 与 `possible_iff` 直接判断给定阈值是必然达到还是可能达到。不同候选对可以需要不同极值配对。

**三位置示例。** 两个相邻对 $[0,1]$ 和 $[1,2]$ 各有权重 1，其他组权重为零。取 $X=\{1\}$、$Y=\{0,2\}$。基准分差为零。将两相邻对各减 1，改为 $[1,1]$ 和 $[0,2]$ 各有权重 1，端点总权不变。新分差为 1，恰好是上界。

## 范围与复核

Lean 证明适用于线性有序交换环上的权重，允许零权、重复记录合并和非整数权重。它要求区间长度最多三项，端点质量已知，并且已有一个合法代表。更长区间、端点估计误差、区间间额外联合约束和经验收益均需单独验证。

在本目录下令 `$proofEnv` 指向 Lean 4.36.0 及配套 Mathlib 路径清单所在目录，运行

~~~powershell
python -B -X utf8 verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log verified.txt
~~~

[verify.py](verify.py) 在独立临时目录中编译，检查 38 个定理的公理报告，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`，也接受无公理的报告。随后由 leanchecker 重放。详见 [verified.txt](verified.txt)。
