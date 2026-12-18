# 已知原始仿射图时，哪些固定值能从目标响应识别

两份候选固定表 `p,q : V → Option K` 共享已知的直接系数 `A` 和名义状态 `b`。节点有限，非零系数遵守同一个严格向前的拓扑秩。节点 `j` 未被赋值时使用原始方程

```text
xⱼ = bⱼ + ∑ᵢ (xᵢ − bᵢ) Aᵢⱼ。
```

后续操作 `f` 在每个字段独立选择不覆盖、覆盖为水平 `uᵢ`、覆盖为水平 `vᵢ`，其中 `uᵢ≠vᵢ`。两侧执行同一个操作。覆盖有最高优先级，不覆盖则保留当下规则。这里没有释放原固定值的操作。每个实验都从原候选出发，观测每个指定目标的绝对值。

## 充要条件

从目标集合 `T` 开始向上追溯。到达的点计入 `R`。若该点在 `p` 中已固定就停止当前分支，否则沿每条非零直接入边把父点加入 `R`。在上述所有后续操作下，两个候选的目标观测相等，当且仅当以下两项同时成立。

- 对 `R` 内有直接父点的每个节点 `j`，必须有 `p j = q j`，包括是否固定与固定的数值。
- 对 `R` 内没有直接父点的每个根节点 `j`，必须有 `(p j).getD (b j) = (q j).getD (b j)`。根节点未固定与固定为其名义值在这里无法区分。

`R` 外的固定表没有额外约束。追溯只用 `p` 即可。这两个条件也恰好刻画允许任意绝对数值覆盖的情形。二水平结论量化所有字段组合，未给出用少数观测恢复固定表的方法。

## Lean 证明

- [Fixed.lean](Fixed.lean) 的 `solution` 和 `unique` 用直接方程定义实际值并证明存在唯一。`unchanged` 证明保持某点和所有更早字段的后续赋值时，该点的实际值不变。
- [Identify.lean](Identify.lean) 的 `mismatch` 处理仅一侧固定的非根节点。保留该节点的当前规则，覆盖其余所有点，再只改变一名直接父点的覆盖水平。其余父点不会变化，两次响应使固定和未固定的差别可见。`one_parent` 证明加权和相等且只剩一个非零系数项可能不同时，该项的输入必相同。
- [Propagation.lean](Propagation.lean) 的 `parent_same` 证明两侧都未固定时可以从子点的全部响应一致推出每个直接父点的全部响应一致。对父点按秩从低到高归纳。为了识别某个父点，保留它及更早点的任意操作，子点留空，直接覆盖所有其他同秩或更晚点。更早的父点按归纳已一致，其他父点由共同覆盖保证一致，故这个父点也一致。此步骤允许不同传播路径抵消。`two_level_iff` 与 `all_iff` 给出两种覆盖条件下的充要性。
- [RealProvenance.lean](RealProvenance.lean) 的 `Provenance.RealProvenance.two_level_iff` 与 `all_iff` 是实数实例。

## 复验

在本目录执行以下命令。其他机器可替换 Lean 4.36.0 二进制目录和写有 Mathlib `LEAN_PATH` 的文本路径。去掉 `--mathlib-path` 只验一般域。

```powershell
$proof = 'C:/local/lean-env'
python verify_provenance.py --lean-bin "$proof/lean-4.36.0-windows/bin" --mathlib-path "$proof/path.txt" --log replay-provenance.txt
```

[脚本](verify_provenance.py) 从 [FieldCriterion.lean](../field/FieldCriterion.lean) 取得有限求和与系数图定义，在新临时目录逐个重编源文件，执行带指定模块名的 `leanchecker --verbose` 并核验公理白名单。结果与源码哈希见 [replay-provenance.txt](replay-provenance.txt)。
