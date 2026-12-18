# 双字段任意赋值，确定性两批的精确最坏查询数

[手写推导](../../research/probes/BATCHES.md)第一节的单点未知部分已证明到原结构方程层。设有 `m` 个非目标字段及一个目标。允许未知支持、未知拓扑、每次同时钉住至多两个不同字段并给任意值，每次从同一基线开始。要从查询结果确定所有合法查询的精确目标响应。最多两批，每批内清单在收到该批响应前确定。

[RealBatch.lean](RealBatch.lean) 中 `Batch.RealBatch.exact_two_batches` 给出

```lean
theorem exact_two_batches (m d : Nat) :
    Possible m ℝ d ↔ m^2 ≤ d
```

因此最优最坏调用数是 **m²**，一批已能达到。包括 `m = 0` 和 `m = 1`。相同结论对任意 `Lean.Grind.Field` 成立，见 [TwoBatch.lean](TwoBatch.lean) 的 `Batch.Structural.exact_two_batches`。一批上界的第二清单恒空，`one_batch_upper` 显式证明该性质。

## 量词与模型

- `Vertex m` 是 `Option (Fin m)`，唯一目标为 `none`。结构方程用位移变量表示。未指定的字段满足 `y_j = ∑ᵢ y_i A_ij`，指定的字段直接取给定值。一个合法黑箱必须由固定的一张无环直接系数表生成，每次只返回唯一解的目标分量。拓扑秩可重复，目标也可有出边。
- `Ask` 允许询问空集、指定目标、颠倒两个输入次序、钉在零点、指定各自独立的任意值。`Plan` 允许任意固定第一清单及从第一批整个实数向量到第二清单的任意确定性函数。列表长度为成本，同一对字段的每次测量分别计数。
- `Solves` 要求存在一个从两批应答到完整响应函数的统一解码器。`Budget` 量化所有合法黑箱。这里是无噪声、零误差的信息复杂度。解码器存在性可用经典选择，查询清单上界由 `once` 显式构造。
- 本目录不声称证明已知单点、随机化、第三批、任意多批或非线性模型的结果。

## 证明路径

1. [Structure.lean](Structure.lean) 和 [Answers.lean](Answers.lean) 从 [FieldCriterion.lean](../field/FieldCriterion.lean) 的原方程唯一解与可实现性出发。记 `B=H−I`，取 `aᵢ=Bᵢₜ`，`Lᵢⱼ=Bᵢⱼ aⱼ`。两个不同输入的响应等于 `aᵢx+aⱼy−Lᵢⱼx−Lⱼᵢy`。非零 `Lᵢⱼ` 要求 `aⱼ≠0`，且沿某个全序向前。反向先取 `Bᵢⱼ=Lᵢⱼ/aⱼ`，零分母时取零，再把目标放到末端，用全点消去构造直接系数。`representation` 得到合法黑箱与这种表示的双向等价。
2. [Model.lean](Model.lean)、[Orders.lean](Orders.lean) 和 [Extension.lean](Extension.lean) 构造共同的第一批响应。令所有 `aᵢ=1`。逐对寻找均非零的 `α,β` 使本对首批全部向量满足 `αx=βy`。找到时按全序保留对应方向；找不到时两个系数都取零。每个全序都会给出同一张第一批应答，因而固定同一张第二批清单。首批完全没测的对可任选这类系数，这与手写证明先取无边的选法等效。
3. [Singles.lean](Singles.lean) 的 `singleton_required` 证明共同分支中每一单点都有非零单问。若遗漏某点，把它放在最前，同时给单点值及它发出的全部系数加一，所有已问响应不变。
4. [Pairs.lean](Pairs.lean) 的 `rank_required` 证明共同分支中每对的全部向量均张成二维。`RankTwo` 直接要求唯一湮灭这些向量的线性形式是零形式。若存在非零核向量，单坐标非零时调整未测方向。两坐标均非零时将两个端点排第一、第二并交换，其他所有对的相对次序保持，反向缩放系数使该对所有回答保持。两种情形都得到不同响应函数，违背正确性。
5. [Count.lean](Count.lean) 对相同分支逐键计重，每单点至少一次，每无序对至少两次。与 `Fin m × Fin m` 的对角及两个方向逐项比较得 `m²`。[Exact.lean](Exact.lean) 给出单问 1 及每对分别测 `(1,0)`、`(0,1)` 的匹配上界。
6. [TwoBatch.lean](TwoBatch.lean) 从任意原始计划删去无信息查询，补回其已知响应后再运行第二批函数，证明成本不会增加。再把规范清单嵌回原始合法查询，得原方程上的充要条件。

## 清洁复验

使用 Lean 4.36.0。在本目录运行以下命令，脚本将源文件复制到全新临时目录，先编译前置模块，再依次编译证明。每个模块都独立运行带显式模块名的 `leanchecker --verbose`，检查公理报告数量、标准公理白名单和编译警告，记录源码 SHA-256。

```powershell
$proof = 'C:/local/lean-env'
python verify_batch.py --lean-bin "$proof/lean-4.36.0-windows/bin" --mathlib-path "$proof/path.txt" --log replay-batch.txt
```

其他机器可换为对应 Lean 二进制目录与载有 Mathlib 的 `LEAN_PATH` 文本。去掉 `--mathlib-path` 即只检查一般域版本，不依赖 Mathlib。依赖顺序与本机结果见 [replay-batch.txt](replay-batch.txt)。
