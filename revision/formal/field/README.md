# 任意域及实数上的精确判据与改写宽度

## 范围

本目录将[有理数证明](../dag/README.md)推广到任意满足 Lean.Grind.Field 的系数类型。另以 Mathlib 定义的实数 ℝ 实例化两条完整定理。[内核重放日志](replay-field.txt)含源文件哈希和各主要定理的公理列表。使用 Lean 4.36.0，实数特化另需 Mathlib 4.36.0，所用提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。

- [FieldCriterion.lean](FieldCriterion.lean) 给出原始直接边权方程的可解性、唯一性及任意干预下的等价判据，证明每个无环严格总效应矩阵都有对应的直接作用矩阵。仅依赖 Std。形式化名称为 FieldEffect.structural_criterion、FieldEffect.induced_cut 等。
- [FieldWidth.lean](FieldWidth.lean) 在 n 个有标号节点上给出统一上界和链式构造的下界。只导入 FieldCriterion。FieldWidth.exact_direct_width 直接使用原始方程的响应定义。
- [RealDAG.lean](RealDAG.lean) 显式核验 Mathlib 实数上的 RealDAG.real_criterion 和 RealDAG.real_width。两者都量化任意大小的有限系统。它们使用精确实数，未分析浮点舍入或含噪观测。

## 怎样读结论

原始方程为每个未被强制的字段使用直接父字段变化量与系数乘积的和，指定字段使用用户输入的变化量。两系统可以有不同拓扑顺序。程序只观察预先确定的目标。所有指定值可独立设置，允许显式指定零。

**判据。** 两系统对任意最多同时指定 k 项的赋值都给出一致目标响应，当且仅当它们在严格总效应图中到目标的距离小于 k 的节点集合相同，且这些节点对应的每个完整入列均相同。严格总效应是 $H-I$，总效应 $H$ 已合并不同路径对相同字段的影响。当不同路径相互抵消、单项影响无法揭示全部结构时，证明使用逐级扩展的非零探针。在原始方程上用唯一解将探针判据转成任意赋值的判据。

**宽度。** 设 $n\ge2,\ 1\le t\le n$。在具有 t 个目标的所有 n 节点模型中，宽度至多 k 下响应相同保证任意宽度下都相同，当且仅当

$$
k\ \ge\ \min(n-1,n-t+1).
$$

这表示整个模型类需要考虑的同时指定字段数上限，不代表所需样本数，也不保证某个具体系统必需这么大的预算。

## 复验

在本目录下，lean 和 leanchecker 可从 PATH 调用时，PowerShell 命令如下。

~~~powershell
$env:LEAN_PATH = (Get-Location).Path
foreach ($m in @('FieldCriterion','FieldWidth')) {
    lean -j 2 -o "$m.olean" "$m.lean"
    if ($LASTEXITCODE -ne 0) { throw "编译失败 $m" }
    leanchecker --verbose $m
    if ($LASTEXITCODE -ne 0) { throw "重放失败 $m" }
}
~~~

要附加显式实数特化，先在有上述 Mathlib 和已编译依赖的 Lake 工程执行 lake env printenv LEAN_PATH（若 Windows 上没有 printenv，可使用 lake env powershell -NoProfile -Command '$env:LEAN_PATH'），将结果保存为环境变量 MATHLIB_LEAN_PATH。该变量应包含 Mathlib 与各依赖的编译路径。回到此目录后再运行

~~~powershell
$env:LEAN_PATH = (Get-Location).Path + ';' + $env:MATHLIB_LEAN_PATH
lean -j 2 -o RealDAG.olean RealDAG.lean
if ($LASTEXITCODE -ne 0) { throw "实数特化编译失败" }
leanchecker --verbose RealDAG
if ($LASTEXITCODE -ne 0) { throw "实数特化重放失败" }
~~~

可选的 [generate.py](generate.py) 只负责从相邻 dag 文件夹的九个有理数源码生成通用版本。两个生成结果均已随附，编译时无须运行生成器。可用下列只读命令检查源码同步性。

~~~powershell
python -B -c "import generate as g; from pathlib import Path; assert Path('FieldCriterion.lean').read_text('utf8') == g.generalize(); assert Path('FieldWidth.lean').read_text('utf8') == g.width()"
~~~

通用证明没有导入有理数定理，验证器直接核验域上的每个证明步骤。三次模块重放均通过。主要定理只依赖 propext、Classical.choice、Quot.sound。这些结论与实际自然语言能否可靠地解析出输入规则是独立问题。
