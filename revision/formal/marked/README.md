# 带私有标记的仿射替换链

[手写模型与边界](../../review/marked/BOUNDARIES.md)的方程、链展开、存在性和极小性已在 Lean 4.36.0 形式化。证明的一般域部分只依赖 Std 与 [FieldCriterion.lean](../field/FieldCriterion.lean)。[RealMarked.lean](RealMarked.lean) 另用 Mathlib 实例化实数。

## 主结论

取共同名义状态 `b`，名义直接系数 `A`。未替换时 `xⱼ−bⱼ=∑ᵢ(xᵢ−bᵢ)Aᵢⱼ`。事件 `e` 在站点 `j` 上把这一方程改为 `xⱼ−bⱼ=rₑ+∑ᵢ(xᵢ−bᵢ)Aᵉᵢⱼ`。这里 `rₑ` 是在名义状态上执行新方程产生的残差。全部系数遵守共同拓扑次序。一个站点可有多个备选标签，每组在同一站点最多执行一个。用 `p e = true` 表示私有替换。一侧执行全部选中事件 `S`，另一侧仅执行 `shared p S` 中的共享事件。

设 `H=I+B`，`B` 是名义严格总效应矩阵。记 `W(f,e)=∑ᵢ H(site(f),i)(Aᵉᵢⱼ−Aᵢⱼ)`，其中 `j=site(e)`。对按拓扑顺序排列的非空子集 `(e₁,…,eₖ)`，目标 `t` 上的链值为

```text
r(e₁) · W(e₁,e₂) · … · W(eₖ₋₁,eₖ) · H(site(eₖ),t).
```

Lean 以逆拓扑顺序存列表，使表头为最后一个事件。链的乘法方向仍从最早事件到最晚事件。以下入口在 `Marked.RealMarked` 或一般域的 `Marked.System` 命名空间中。

| 定理 | 结论 |
|---|---|
| `explicit_sum` | 任意两个满足直接方程的状态在目标上的差，恰为含至少一个私有事件的所有子链之和。空集和全共享子集记零。 |
| `distinguish_iff` | 在向下封闭的允许族中，存在某个能使输出不同的允许组，当且仅当存在含私有标记、起点残差、全部转移和某个末端增益都非零的允许链。 |
| `minimal_certificate` | 两类集合的包含极小成员逐个相同。 |
| `certificate_value` | 极小链的实际差在每个目标坐标都等于该链值。 |
| `budget_iff` | 另加任何向下封闭预算后，两类存在性仍等价。 |

允许多个目标，`target : T → V` 指定输出坐标，区分指至少一个坐标不同。目标本身可被替换。存在性定理没有假设无抵消，一个更大的组可能因不同子链相互抵消而无法区分。两个固定候选或必须整包出现的私有事件若不满足向下封闭，只能直接使用求和式。定理不含噪声、阈值、概率或复杂度保证。

## 可核验依赖

1. [Subsets.lean](Subsets.lean) 定义对所有子序列求和的 `zeta`，用长度归纳证明全零反演和非零见证的双向转移。结论涵盖任意多个目标坐标。
2. [Chains.lean](Chains.lean) 定义单链值 `chain` 与标量递推 `eval`。证明减掉只执行共享事件的响应后，恰好剩下所有带标记链之和。`marked_live` 将非零链值拆成各因子非零。
3. [Kernel.lean](Kernel.lean) 中 `increments_cons` 与 `eval_sum` 分别给出 `dₑ=rₑ+∑_{f<e}d_f W(f,e)` 和 `∑dₑH(site(e),t)`。由名义直接系数生成 `H`，证明对角为一、逆序项为零及 `W_forward`。
4. [Edits.lean](Edits.lean) 的 `Obeys` 直接使用未修改与修改后的局部方程，`Affine` 平移回名义状态。`state_iff` 给出全部合法组的存在唯一性。`actual_difference` 对两侧满足直接方程的任意状态成立。
5. [Equivalence.lean](Equivalence.lean) 的 `Runs` 要求两侧状态满足上述直接方程，`state_runs` 显式构造见证。`Certificate` 使用允许族、私有标记和每个因子的非零条件。存在等价与极小等价不依赖实现中的搜索算法。
6. [Enumeration.lean](Enumeration.lean) 证明 `parts` 恰枚举所有子序列，`once_each` 保证不重复且同一标签集合至多一项。`explicit_sum` 把递归表达式写成该枚举上的显式总和。

## 清洁复验

在本目录执行以下命令。可用其他安装目录替换 Lean 路径和 Mathlib 的 `LEAN_PATH` 文本路径。去掉 `--mathlib-path` 则仅检查一般域证明。

```powershell
$proof = 'C:/local/lean-env'
python verify_marked.py --lean-bin "$proof/lean-4.36.0-windows/bin" --mathlib-path "$proof/path.txt" --log replay-marked.txt
```

[verify_marked.py](verify_marked.py) 在全新临时目录按上述依赖从源文件编译，每个模块单独运行 `leanchecker --verbose 模块名`，拒绝警告、未完成证明和非标准公理报告。源码哈希、内核重放与公理清单见 [replay-marked.txt](replay-marked.txt)。
