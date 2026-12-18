# 只知道起点和终点频次时，完整覆盖的保底分数

[RankCoupling.lean](RankCoupling.lean) 的输入是 $n$ 条记录。每条记录对应一个真实闭区间 $[l_i,r_i]$，相同端点或相同区间可以反复出现。已知两端各自的完整频次，未知它们原本如何配对。允许限制 $l_i\le r_i\le c(l_i)$，其中 $c$ 单调不减。至少存在一种符合约束的配对。

对任意有限候选集合 $X$，把 $X$ 的极大连续段记为 $\mathcal R(X)$。一条记录的整个区间都落在 $X$ 内时得一分。`common_witness` 和 `guarantee_iff` 证明

$$
\min_{\text{可行配对}}\ \#\{i:[l_i,r_i]\subseteq X\}
=\sum_{[a,b]\in\mathcal R(X)}
\max\bigl(0,\#\{i:r_i\le b\}-\#\{i:l_i<a\}\bigr).
$$

**同一份升序配对同时达到所有 $X$ 的最小值。** 因而要判断一个候选能否在所有可行配对下保证至少 $z$ 分，比较右式与 $z$ 即可。若 $n>0$，把记录等概率抽样时，除以 $n$ 就得到完整覆盖概率的下界。

## 例子

起点是 1 和 2，终点是 2 和 3。升序配对得到 $[1,2],[2,3]$，交叉配对得到 $[1,3],[2,2]$。两者都合法。候选 $\{2\}$ 分别得 0 分和 1 分，表明单看两端频次无法识别实际得分。公式给出可实现的保底分数 0。候选 $\{1,3\}$ 无法覆盖任一记录，按两个单点段计算时同样得到 0。若错误地用整个 $[1,3]$ 代替候选，就会误计两条。

## 形式化路线

- `sorted` 将第 $i$ 个次序统计量定义为累计频次首次超过零基下标 $i$ 的端点值。`sorted_mono`、`cdf_sorted` 和 `sorted_frequency` 证明次序和全部重复次数。`margins_iff_frequency` 证明累计频次相等恰好等价于每个取值的频次相等。
- `sorted_legal` 和 `sorted_capped` 用集合包含比较累计频次，证明同秩配对满足原先的合法性与单调上限。
- `block_lower` 和 `sorted_block` 处理单个连续段。完整落在段里的记录是终点不晚于 $b$ 的记录减去其中起点早于 $a$ 的记录。升序配对后这两个条件各自对应一个下标前缀，交集恰好取到两者较小的基数。
- `extend_run`、`meeting_runs_equal`、`covered_union` 和 `runs_disjoint` 证明每条被完整覆盖的记录落入唯一极大连续段。`score_sum`、`sorted_score` 和 `simultaneous_min` 将单段结果推广至任意有限候选。空集合和零条记录也在计数定理范围内。

这里研究单一真实区间的经验频次。若多个区间是同一问题下可替代的完整证据组，布尔“任一组命中”具有不同语义。不可把此处的频次分数当作该布尔任务的真实概率。此证明也没有包含估计误差、从不完整的单边频次恢复真配对、任意附加联合约束或首创性结论。

## 复核

在本目录下，令 `$proofEnv` 指向本机 Lean 4.36.0 及预编译 Mathlib 路径清单所在目录，运行

~~~powershell
python -B -X utf8 verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log verified.txt
~~~

[verify.py](verify.py) 在独立临时目录中重新编译模块，逐项检查 32 个定理的公理报告，允许 `propext`、`Classical.choice` 和 `Quot.sound`，最后用 leanchecker 重放。源文件 SHA-256 和成功记录见 [verified.txt](verified.txt)。
