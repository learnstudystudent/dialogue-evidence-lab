# 压缩共享段、例外前驱分支与最短路判据

[手写推导](../../review/marked/FPT.md)中从仿射方程到确认集合判定的主结论已用 Lean 4.36.0 证明。这里允许只有共享选项的中继站点完全无法自行激活，也允许所有站点均缺少激活选项。实数入口见 [RealCompressed.lean](RealCompressed.lean)，一般域入口见 [Ordinary.lean](Ordinary.lean) 与 [BudgetCut.lean](BudgetCut.lean)。

## 结论与边界

- `Compressed.original_iff` 将真实区分测试的存在性等价为私有站点图上存在总长不超过 `k` 的路径。路径必须至少经过一个私有站点。若选定某一整条非零链直接执行，输出仍可能因其他子链抵消。证明依赖剩余合法族向下封闭。
- `Compressed.mandatory` 对任意动作目录证明站点 `j` 属于每个合法充分确认集，当且仅当 `sⱼ+dⱼ≤k`。这里不需要激活假设。
- `Compressed.private_cut` 在**只有私有选项所在的站点必须可共享激活**这一条件下，将充分确认等价为覆盖强制项且切断剩余普通有向图。`private_decomposition` 明示剩余违规路径必有零长度前缀，最后一段加目标尾恰好用完预算。
- `Compressed.xi_cut` 对完全任意动作目录给出按最小例外集合分支后的充分性充要条件。它直接以两侧原方程唯一解对所有剩余测试均相等为左侧。右侧依次检查初始强制项、保留例外点能否自行形成违规路径、再次压缩后出现的新强制项、固定最短路子图中的可达性。三个参数版本的抽象入口是 `base_iff`、`delta_iff`、`xi_iff`。

这里的模型为每个站点最多一个动作、不同站点独立选择、私有和共享均使用共同拓扑次序。确认只删除私有选项。每个共享动作消耗一个单位，私有动作不消耗共享预算。输出可为多个指定目标坐标。不同站点的组合存在额外禁配时，上述路径拼接未必成立。

形式化覆盖可行路径、任意指定确认集合的安全性、任意固定分支的剩余图与普通删点判据。算法的最小价格求解还需对固定图做加权顶点割，并比较各分支费用。本目录没有证明流算法实现、分支的枚举程序、复杂度上界、Python 与 Lean 的程序等价性或学术优先权。

## 对照符号

`Graph` 用自然数费用关系 `src j a`、`arc i j w`、`dst j d` 表示起点段、站点间一段和终点段。一个关系可以包含平行段，空关系等价于不可达。经 `shortest` 后每个关系只保留最小费用。当 `G=compressed D p target` 时，它们正是最少的共享次数 `sⱼ,Lᵢⱼ,dⱼ`。顶点用 `(站点, 私有标志)` 表示。压缩后可选顶点只保留有私有选项的 `(j,true)`，每站点一个，所有共享角色都在段内。

`U` 是顶点范围，`A` 是删点谓词，`Left U A` 表示删后顶点。`Forced G k` 是单个私有点即能超出安全要求的站点。`Free G U k` 去掉这些点。`Miss` 表示有强制项仍未删。`Feasible` 指存在长度至多 `k` 的路径，因而对确认而言是违规情形。

## 证明路线

1. [Lengths.lean](Lengths.lean) 在每条有限边满足 `sⱼ≤1+Lᵢⱼ` 时，将违规路径分为未删强制点与零费用前缀加末跳。普通图允许零长边和满足 `Lᵢⱼ+dⱼ=k` 的终端边。即便一条普通图路径在首个终端边后仍继续，截到该边已经产生合法违规见证。
2. [Contract.lean](Contract.lean) 对任意不可删中继集合 `R` 双向展开和收缩。首次压缩用 `through_iff` 排除仅含共享动作的路径。异常分支中用 `collapse_iff` 单独保留全程仅用例外中继的违规情形。
3. [Exceptions.lean](Exceptions.lean) 用首跳替换证明经中继后普通前驱仍满足数值条件。`branch_iff` 对任意固定的保留例外集合成立。保留例外点独自违规时整个分支均无解。
4. [Shortest.lean](Shortest.lean) 用自然数强归纳证明非空段费用存在最小值。逐段取最短保持预算可行性与良好前驱条件，允许两次压缩都取最短。
5. [Roles.lean](Roles.lean) 和 [Ordinary.lean](Ordinary.lean) 由 [access](../access/README.md) 的末私有事件分解，把实际动作链与双角色图逐段互译。每个激活的私有站点都能把私有前缀换成在同一站点的一次共享动作，继续沿原段前进。站点上的后续转移只依赖所在站点。
6. [Slack.lean](Slack.lean) 给出 `Good → Delta → Xi`。删初始强制点后，以可经过剩余私有点的最短前缀 `ξᵢ` 和最短后缀 `δⱼ` 衡量。最弱的普通点条件只在 `ξᵢ+Lᵢⱼ+δⱼ<k` 时要求 `sⱼ≤1+ξᵢ+Lᵢⱼ`。`xi_minimum` 证明此最小值条件等价于对全部可行前后缀量化。严格小于 `k` 的整数长度容许额外一个单位，所以二次压缩并删新强制项后不再有长度小于 `k` 的路径。
7. [Tight.lean](Tight.lean) 在不存在更短路径的前提下，把恰好用满预算的路径映射为固定的最短路子图。反向拼接依靠各点最短前缀长度唯一，包含零长边时也成立。该图在后续删除普通点前确定。
8. [Branches.lean](Branches.lean) 先删强制点，再按例外前驱删留划分，收缩保留的例外点，剔除新增强制项，最后只检查固定图的可达性。`ξ`、`δ`、基准三种分类均可使用此法。零前缀判据仅用于已证明其条件的情形，最强的 `ξ` 分类允许首段正长。[BudgetCut.lean](BudgetCut.lean) 把该结论接回原始方程，并证明每个未通过最强普通点条件的私有站点一定缺少共享激活选项。

## 清洁复验

```powershell
$proof = 'C:/local/lean-env'
python verify_compressed.py --lean-bin "$proof/lean-4.36.0-windows/bin" --mathlib-path "$proof/path.txt" --log replay-compressed.txt
```

在本目录运行。可替换 Lean 二进制目录和写有 Mathlib `LEAN_PATH` 的文本路径。省略 `--mathlib-path` 时只验一般域。脚本把 [field](../field/FieldCriterion.lean)、[marked](../marked/README.md)、[confirm](../confirm/Hitting.lean)、[access](../access/README.md) 中需要的前置源文件及本目录源文件复制到新临时目录，从零编译并对每个模块运行 `leanchecker --verbose 模块名`。源码哈希、公理报告、模块重放及汇总见 [replay-compressed.txt](replay-compressed.txt)。
