# 有查询预算时，哪些证据组能被识别

[VisibleRoof.lean](VisibleRoof.lean) 研究一个有明确边界的问题。假设可对允许的任意候选集合询问“是否完整覆盖一组证据”，这些布尔答案能确定哪些证据组？对一篇有序文档，何时可以用一个单调整数序列精确保留这些答案？

## 1. 对任意证据族，能识别的是可查极小组

一个查询 $X$ 和一个证据组 $g$ 都是有限集合。原始族 $F$ 可以含任意多个这样的组。记

$$
H_F(X) \iff \exists g\in F,\ g\subseteq X,
\qquad
V_A(F)=\{g\in F:g\in A,\ \nexists h\in F,\ h\subsetneq g\}.
$$

$A$ 是允许查询的集合族。若 $X\in A$ 且 $Y\subseteq X$，要求 $Y\in A$。非负成本总和不超过预算是一个例子。`same_under_budget` 覆盖取值在任意预序集的单调成本，包括同时受多项预算限制的逐分量比较。

**可识别性。** `same_iff_visible` 证明

$$
\bigl(\forall X\in A,\ H_F(X)\leftrightarrow H_G(X)\bigr)
\iff V_A(F)=V_A(G).
$$

若允许查询的 $X$ 命中，在它的全部证据子组中取基数最小者。该组全局极小，又因向下封闭而可查。因此 $V_A(F)$ 足够回答所有允许的查询。反向看，可查极小组恰是允许查询中按包含关系极小的正例，故答案相同就能确定同一批可查极小组。

**任意形状限制。** `visible_required` 证明任一等价证据族都必须包含 $V_A(F)$。`representable_iff` 进一步证明，存在一个与 $F$ 在 $A$ 上等价、每组都满足性质 $P$ 的族，当且仅当 $V_A(F)$ 中每一组都满足 $P$。取 $P$ 为文内非空闭区间即可识别适用情况。允许不可查组和冗余超集不连续。

## 2. 固定取 k 项时的例外和修复条件

`non_down_counterexample` 考虑只能询问恰好两项的情形。令 $F=\{\{1\}\}$，$G=\{\{3\}\}$。两族都没有可直接查询的极小组，但 $X=\{1,2\}$ 对 $F$ 命中、对 $G$ 未命中。只把“至多”换成“恰好”会让前述结论失效。

`pad_query` 和 `padded_hit` 证明了一个充分条件。若有已知位置集合 $P$，$|P|\ge k$，且 $P$ 与 $F,G$ 两族中的每一组都不相交，那么每个 $|X|\le k$ 都能扩展为 $X\subseteq Y\subseteq X\cup P$，$|Y|=k$。两族的答案从 $X$ 到 $Y$ 分别保持不变，即使 $X$ 原本就含部分填充物也成立。

`exact_k_iff_at_most` 与 `exact_k_iff_visible` 从而证明恰好 $k$ 项上的答案相同、至多 $k$ 项上的答案相同、至多 $k$ 项的可查极小组相同，三者等价。这需要能主动选取补齐后的查询，不能据此推断被动收集的一批 top-k 日志足以恢复全部证据组。

## 3. 单文档中唯一的受限上包络

位置取 $1,\ldots,n$。对任意 $i$，记 $c_i$ 为从该位置起能完整查询到的最远端点。若连单点都不可查，取 $i-1$。用 $T$ 表示可查极小区间的端点对集合，定义

$$
c_i=\max(\{i-1\}\cup\{r:i\le r\le n,\ [i,r]\in A\}),
\qquad
e_i=\max(\{i-1\}\cup\{r:[l,r]\in T,\ l\le i\}).
$$

从向下封闭性可知，$c_i$ 单调不减，文内非空区间 $[i,r]$ 可查当且仅当 $r\le c_i$。`cap_mono` 和 `allowed_iff_cap` 形式化了这两点。

`profileEquiv` 和 `boundedEquiv` 构造互逆映射。任意可查区间反链都唯一对应一个满足以下条件的序列，反向也成立。

$$
e_0=0,\qquad e_{i-1}\le e_i,\qquad i-1\le e_i\le c_i\le n\quad(1\le i\le n).
$$

解码时仅在 $e_i>e_{i-1}$ 且 $e_i\ge i$ 处取 $[i,e_i]$。第二个判断排除了基准线 $i-1$ 的自然上升。Lean 把序列写为自然数上的函数，在 $n$ 之后恒为 $e_n$，使两个编码可以直接比较函数相等。证明也覆盖 $n=0$。

**主结论。** `unique_profile_iff` 证明对任意原始族 $F$，存在唯一一个能在 $A$ 上精确恢复 $H_F$ 的上述受限序列，当且仅当所有可查极小组都能写成 $1,\ldots,n$ 内的非空连续区间。`same_iff_encode` 证明对于符合该条件的两个族，序列相同与允许查询的答案全部相同等价。`encode_decode` 证明每个合法的受限序列都能由解码得到的组族实现。

例如，$n=5$，允许任意至多两项的查询。若原始组为 $\{1,2\},\{4\},\{1,3,5\}$，第三组非连续且在该预算下不可查。两组可查极小证据给出 $c=(2,3,4,5,5)$ 和 $e=(2,2,2,4,4)$，解码只在位置 1 和 4 产生组。若额外允许至多三项的查询，第三组成为可查极小组，单一文档内的连续区间表示随之失去精确性。

## 4. 证明范围和复核

上述可识别性针对全部允许查询的确定性布尔答案。有限采样的学习难度、噪声、路径数、最少比特数、是否要求非空组族并覆盖已知全集，都需要单独分析。本模块没有把抽象的许可谓词转成可执行判别器。`cap`、`visibleIntervals` 和 `encode` 在 Lean 中使用经典逻辑定义。`roof` 和 `jumps` 对给定端点集和序列是可计算的。组合性质与编码规格的形式化本身不构成首创性证明。

本次使用 Lean 4.36.0，配套 Mathlib 检出版本为 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录下，令 `$proofEnv` 指向含 Lean 二进制目录和已编译 Mathlib 路径清单 `path.txt` 的目录，运行

~~~powershell
python -B -X utf8 verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log verified.txt
~~~

[verify.py](verify.py) 将源码复制到独立的临时目录，重新编译，检查 42 个定理和 2 个双射定义的公理报告，最后用 `leanchecker --verbose VisibleRoof` 重放。允许的依赖仅有 `propext`、`Classical.choice`、`Quot.sound`。详见 [verified.txt](verified.txt) 中的 SHA-256 和重放结果。
