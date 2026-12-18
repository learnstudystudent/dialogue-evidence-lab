# 单脉冲询问需要多少次？Lean 形式化证明

**范围**　每次试验都回到同一初值。允许指定一个源字段变化 $+1$，可以再明确指定另一个字段变化 $0$。宽度 1 禁止第二项，宽度 2 允许第二项。一次返回所有指定目标的精确变化量。只能选择下一个源和是否阻断一个其他字段。决策可以完全取决于之前的目标向量。要求对每个有向无环线性系统都成功，零误差。计量单位是最坏情况下的黑箱调用次数。

**完成条件强于复述探针答案。** 每个终止叶上仍与观测相容的任意两个模型，必须对宽度预算内的**任意赋值**给出相同目标响应。算法并不需要区分预算内行为相同的不同内部结构。

## 四个精确界

取 $n\ge2$，固定非空目标集合 $T$，$t=|T|$。已知顺序时采用 $1,\ldots,n$ 编号，$m=\max T$。未知顺序只假设对手提供的每个系统都无环，两份候选模型所需顺序可以不同。

| 拓扑顺序 | 宽度 | 最坏最少次数 | 核心 Lean 定理 |
|---|---:|---:|---|
| 未知 | 1 | $n-\mathbf 1_{t=1}$ | Query.unknown_one |
| 未知 | 2 | $n-\mathbf 1_{t=1}+(n-t)(n-2)$ | Query.unknown_two |
| 已知 | 1 | $m-1$ | Query.Ordered.known_one |
| 已知 | 2 | $m-1+\sum_{j<m,\ j\notin T}(j-1)$ | Query.Ordered.known_two |

每条命题均为“预算 d 内存在正确决策树”当且仅当“表中数值不超过 d”。在 Lean 中 Fin n 从 0 编号，故论文中的 $m-1$ 写作 m.val。单目标时，未知顺序宽度 2 为 $(n-1)^2$，已知顺序且目标在末位则为 $n(n-1)/2$。参见 [Unknown.lean](Unknown.lean)、[OrderLower.lean](OrderLower.lean) 和 [Triangular.lean](Triangular.lean)。

上述结果在 Std 中对任意 Lean.Grind.Field 成立。可选的 [RealQuery.lean](RealQuery.lean) 另行实例化了 Mathlib 实数 ℝ 上这六个定理。

**有限字母集注意事项。** 对抗构造会对已有的总效应 1 再加上 1。以实数为底域时构造用到 2，不能直接推出把总效应限制在 $\{0,1,-1\}$ 的模型下界。任意域结论允许系数取满该域，和切出域的任意子集不同。证明只需要域中 $1\ne0$ 和可消去性，当域的特征为 2 时 $1+1=0$ 仍不同于原来的 1。

## 为什么这确实覆盖自适应算法

[DirectTree.lean](DirectTree.lean) 的 DirectTree 是用归纳命题定义的确定性决策树存在性。初始模型集合为全部无环直接矩阵，或已知顺序下所有允许的直接矩阵。每个节点用当前仍可行的模型集合 S 描述。

- done 可提前终止，前提为 S 中任意两份模型已满足原始直接结构方程的 DirectAgreement。
- step 须先选一个合法探针，再对每个可能的完整返回向量分别证明剩余深度可完成。下一个问题可依当前完整答案任意变化。矛盾分支允许立即终止。
- Returned 用原方程 Solves 定义返回值。returned_iff 和 direct_bridge 将此决策树与严格总效应矩阵上的决策树来回转换。依赖前序的 [FieldCriterion.lean](../field/FieldCriterion.lean) 中的解存在唯一性、等价判据及任意无环严格总效应矩阵的可实现性。

这是最坏深度下的存在性与不可能性证明。决策树本身是命题，未生成可执行策略对象。对于不可枚举的实数回答空间，存在证明可使用经典选择。实际恢复程序见 [recover.py](../../review/cross/recover.py)，本证明没有对该 Python 文件进行形式化等价验证。

## 上界的实际决策

严格总效应矩阵 $B=H-I$。若观察的目标不同于源 $i$ 和被固定的节点 $j$，询问 $(i;j)$ 产生 $B_{it}-B_{ij}B_{jt}$。先作单项探针得到目标列。未知顺序时，对每个非目标 $j$，若存在 $B_{jt}\ne0$，从已得到的列中选一个这样的 $t$。询问所有 $i\notin\{j,t\}$ 的 $(i;j)$。行 $j$ 因对角为零已知，行 $t$ 因无环且 $j$ 影响 $t$ 也必为零。不存在这样的目标时该列不影响预算内响应，可以跳过。证明为统一最坏计数，也允许在此情形任取目标补齐无关询问。

[Upper.lean](Upper.lean) 在单项探针留下的非空相容集合中任选一份代表来决定所用目标。该选择不需要知道真实模型，因为所有相容模型在第一批恢复出的目标列上已经完全一致。已知顺序时直接用所有 $i<j<m,\ j\notin T$ 的双项探针，另配 $m-1$ 个单项探针，见 [OrderUpper.lean](OrderUpper.lean)。

## 下界的对抗论证

[Query.lean](Query.lean) 的 lower_tree 沿基准模型的回答分支归纳。给每个替代模型分一个不同标签，要求它与基准的行为不同，同时每条合法探针只能排除标签等于 tag(q) 的替代模型。执行一步最多去掉一个标签，叶子上不能有标签剩下。该论证允许下一步依据整向量改变，因此覆盖所有上述确定性自适应树。

未知顺序的 [Star.lean](Star.lean) 与 [Lower.lean](Lower.lean) 固定一个目标作为汇点，基准只允许每个非目标向该点产生单位总效应。三类替代分别迫使算法分辨一个非目标中间列的指定位置、一个源到汇点的响应以及多目标时汇点到另一目标的响应。代码证明三类标签的相容性、差异性及差异集合不交。

已知顺序的 [OrderLower.lean](OrderLower.lean) 采用最大目标作汇点，基准及每次扰动均只向后连边。对 $i<m$ 的单项标签，同时扰动 $i$ 到汇点及所有较晚、位于汇点之前的非目标列。若查询阻断其中一个节点，变化恰好抵消。对 $i<j<m,\ j\notin T$ 的标签仅扰动 $i$ 到 $j$。该对抗族给出已知顺序下的单脉冲精确下界，不依赖连续维数论证。

## 复验

从本目录运行。需要 Python 3.10 以上版本及 Lean 4.36.0，默认从 PATH 查找 lean 和 leanchecker。也可提供 --lean-bin 指定工具目录。

    python -B verify_query.py

脚本在空临时目录中仅复制 .lean 源文件，覆盖基础模块 FieldCriterion 及全部 11 个通用查询模块。逐个编译，校验主要公理报告的数量和白名单，再用 leanchecker --verbose 加具体模块名重放。未读本地现成的 .olean 文件。

可选实数特化使用 Mathlib 4.36.0。将已配置 Mathlib 及依赖的 LEAN_PATH 存入 UTF-8 单行文本文件，路径应为绝对路径并按系统环境变量分隔符连接。执行

    python -B verify_query.py --mathlib-path path.txt --log rerun.txt

独立重放的顺序为 FieldCriterion、Query、Schedule、Star、Upper、Lower、DirectTree、Unknown、Ordered、OrderUpper、OrderLower、Triangular，最后可选 RealQuery。参见[含实数的清洁构建记录](replay-query.txt)。本轮 Mathlib 提交为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。

## 不能从此处推出的结论

这些下界约束询问的输入形式。允许单次同时写入两个任意非零实数、支持宽度超过 2、仅有含噪近似输出、允许错误或随机策略都需要新的论证。[原研究说明](../../review/cross/QUERY_COMPLEXITY.md)的已知顺序任意赋值维数论证不属于这次 Lean 核验。此处也没有证明学术首创性、真实对话样本效率或在线性能。
