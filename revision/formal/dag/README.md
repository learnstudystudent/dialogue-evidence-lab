# 多父依赖的受限可观测等价判据

核心七个模块之外，[Width.lean](Width.lean) 证明宽度上界与反例族，[FinalWidth.lean](FinalWidth.lean) 通过双向构造将其提升到原始直接系数方程。依次放在 Realize 之后编译即可。参见[任意域及实数证明](../field/README.md)与[总验收](../../reports/phase2_replay.txt)。

本目录核验[数学附录](../../review/DAG_EXTENSION.md)的核心等价定理。主证明只使用 Lean 4.36.0 的 Std，系数及干预量采用精确有理数 Rat。允许两份模型有不同的拓扑排序，不要求非零路径的总效应同号。本文列出的七个文件均已从源码编译，并逐模块用 leanchecker 重放。见[核心模块日志](replay-core.txt)。

## 直接面对原方程的结论

在 [Structural.lean](Structural.lean) 中，Solves 只使用直接边权 A，对改写集 l 内各点指定变化量 u，对其他点将上游变化乘以直接系数后相加。DirectAgreement 要求两模型对每个无重复且长度不超过 k 的改写列表、每个有理赋值函数、每一对方程解，所有目标上的答案相同。solution_exists 给出解存在性，unique_solution 给出唯一性，排除了无解时的空真情形。

该文件中的精确判据为

~~~lean
theorem structural_criterion (vs : List V) (h : Acyclic A r) (g : Acyclic D s) :
    DirectAgreement vs A D T k ↔
      Same (induced A r h vs) (induced D s g vs) T k
~~~

V 是带可判等性的节点类型。研究有限系统时取 V 为 Fin n、vs 为所有标签各一次的列表。更一般地，本定理允许在任意列表 vs 上定义求和，重复或漏项时解释成该列表指定的相加规则。A、D 均为原图的直接系数，h、g 要求非零边严格增大各自的自然数秩。T 是任意目标谓词，k 是任意自然数。当前值对两模型相同，证明比较相对该基线的变化量。

矩阵 B 为附录 $H-I$ 的严格部分，故对角是 0。由 [Direct.lean](Direct.lean) 的 induced 依秩递归计算，induced_eq 给出 $B=(I+B)A$。Visible B T k j 按预算递归，等价于 j 在 B 的非零图中到 T 存在一条长度小于 k 的路径。Same 要求两图具有相同可见集合，并在其中每个节点上具有相同的完整入列。由 [Realize.lean](Realize.lean) 的 induced_cut 反向得到，每个无环的严格总效应 B 都有直接模型 A 使 induced A 恰为 B。

## 证明分解

| 文件 | 核心结果 |
|---|---|
| [Effect.lean](Effect.lean) | 可见列 Same 与单位探针 Tests。cut 逐次将经过被固定节点 a 的贡献按 $F_{it}-F_{ia}F_{at}$ 扣除。 |
| [Recover.lean](Recover.lean) | 必要性。向上游延伸非零探针时若捷径仍有响应便保留原探针，否则增加一个固定零位移的节点使响应非零。比较是否额外指定当前节点的两次输出，唯一恢复整列。 |
| [Criterion.lean](Criterion.lean) | 充分性。证明 $F_{it}+\sum_{j\in l}F_{ij}B_{jt}=B_{it}$，再由无环性从入列计算中去掉该列自身的标记，归纳缩短列表。exact_criterion 给出单位探针等价。 |
| [Observe.lean](Observe.lean) | 任意赋值的 response_criterion。将指定值乘相应响应并相加，直接指定目标时采用指定值。 |
| [Direct.lean](Direct.lean) | 从 A 构造 B，证明 cut_expands 对应上游贡献在被指定节点处停止。 |
| [Structural.lean](Structural.lean) | 将任意赋值解代入原始方程逐点验证，证明解的存在性、唯一性和直接系数版本的等价定理。 |
| [Realize.lean](Realize.lean) | 证明任意无环 B 所需的直接系数为 cut B vs。完整节点列表上先证 $(I+B)A=B$，再用方程唯一性推出反向构造。 |

## 本地重放

在本目录打开 PowerShell。使用同一版本的 lean 和 leanchecker，确保可从 PATH 调用。

~~~powershell
$env:LEAN_PATH = (Get-Location).Path
$modules = @('Effect','Recover','Criterion','Observe','Direct','Structural','Realize')
foreach ($m in $modules) {
    lean -j 2 -o "$m.olean" "$m.lean"
    if ($LASTEXITCODE -ne 0) { throw "编译失败 $m" }
    leanchecker --verbose $m
    if ($LASTEXITCODE -ne 0) { throw "重放失败 $m" }
}
~~~

七个模块中打印的主要定理仅依赖 propext、Classical.choice、Quot.sound。重放核验编译对象，未核验 Python 源码与 Lean 定义逐字等价，也不涉及真实语言抽取效果、有限字母集计数递推或学术原创性。
