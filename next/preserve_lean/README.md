# 整段保留与双预算修复的 Lean 证明

[Lean 源文件](WholeProtection.lean) · [验证入口](verify.py) · [本次重放记录](verified.txt) · [手算证明与用例](../passage/PRESERVE.md) · [独立 Python 实现](../passage/preserve.py)

**核心结论。** 若每个原段都可能单独成为一份有效证据，修复后对所有按完整原段判断的标注都不退步，当且仅当修复前已完整的每个原段仍然完整。若原段非空且互不相交，费用由两项非负可加的整数资源组成，对完整原段的价值按段相加，则能把这个约束下的优化严格化为一次剩余背包问题。

这份代码由 Lean 4.36.0 编译并经原生 leanchecker 重放。42 项具名 theorem 包含辅助结论。各项公理依赖均在 propext、Classical.choice、Quot.sound 三项标准公理内。验证入口在含中文及空格的路径和 CRLF 文件上也能产生相同的记录，并拒绝改动后的源文件。

## 1．任意未知标注下哪些变化不会丢分

位置集合用有限集合表示，原段编号来自有限类型 I，每个编号 i 对应一组句子 $B_i$。假定原段边界事先给定，不依赖当前人工答案。取任意句子集合 X，定义

$$C(X)=\{i:B_i\subseteq X\},\qquad E(G)=\bigcup_{i\in G}B_i.$$

F 是任意非空标注族，族中每个 G 是非空原段编号集合。命中需要至少一份证据的全部句子都在 X 中。记

$$H_F(X)\iff \exists G\in F,\ E(G)\subseteq X.$$

[第 39 行](WholeProtection.lean#L39) 的 safe_pointwise 给出逐段形式，[第 72 行](WholeProtection.lean#L72) 的 safe_iff 和 [第 80 行](WholeProtection.lean#L80) 的 safe_iff_lock 进一步证明

$$\big(\forall F,\ H_F(X)\Rightarrow H_F(Y)\big)
\iff C(X)\subseteq C(Y)
\iff E(C(X))\subseteq Y.$$

- 充分性沿包含关系直接传递。必要性选择只包含被丢失原段的一份单段标注即可。若业务不允许所有单段标注，充分性仍在，必要性需重新讨论。
- [projection_exact 与 projection_hits](WholeProtection.lean#L88) 验证去掉所有未构成完整原段的散句，既不增加也不减少完整原段集合，对任一这种标注的判分相同。
- [safe_mono_predicate](WholeProtection.lean#L83) 将充分性推广到完整段集合上的任意单调判据。以上部分无需原段互斥。换成局部摘录匹配、排序、措辞和生成质量等判据时没有这项保证。

## 2．何时一次剩余背包就能得到受保护的最优解

接下来额外要求每个原段非空、两两不交。允许句子属于任何原段之外。A 是允许取句的候选池。对两项非负整数单句费用 $c_1,c_2$ 和预算 $k,w$，假定旧选择 $X\subseteq A$ 已可行。每段价值 $v_i$ 是非负整数，目标为全部完整段价值的和。

锁定 $L=C(X)$。仅把 $C(A)\setminus L$ 中的原段交给剩余优化器。每段的两项费用分别按该段所属句子累加，从两项总预算中各自扣除锁定原段所用的同类费用。记剩余可行选择为 G，修复结果为 $Y=E(L\cup G)$。

| Lean 入口 | 证明覆盖范围 |
|---|---|
| [complete_expand、expand_cost、expand_size](WholeProtection.lean#L102) | 非空且不重叠时，展开再取完整段恰好得到原编号集合，展开的成本和句数也可按段相加 |
| [fits_expand、fits_project](WholeProtection.lean#L167) | 原段费用与句子费用等价，删掉散句不增加任一预算 |
| [fits_remainder](WholeProtection.lean#L190)、[protected_projection](WholeProtection.lean#L220) | 任何受保护可行解都映射到剩余可行解，反向加回锁定集合可行 |
| [optimal_iff](WholeProtection.lean#L239)、[optimum_value](WholeProtection.lean#L394) | G 是剩余最优解，当且仅当 G 与 L 不交且修复结果在所有不退步的句子方案中最优。最优价值等于锁定价值加剩余最优价值 |
| [strict_repair](WholeProtection.lean#L276) | 令第一项费用为句子数，第二项为逐句整数成本，上限取 X 实际使用的两项费用。存在不增加任一费用、不扩大候选池且保留全部完整段的最优修复 |
| [growth_iff、single_residual_iff](WholeProtection.lean#L290) | 存在至少多保留一段的可行修复，当且仅当有一个未锁定原段完整包含于候选池，且能单独放入两项剩余预算 |

最后一条只说明有可能多取一整段，不说明这段必为真实证据。代理价值为零时，价值最优解也可能不选它。

## 3．选择器和程序的边界

[bellman_skip、bellman_take](WholeProtection.lean#L357) 直接给出双预算的递推。若某段不在池中或单独不可负担，就跳过它。否则比较跳过的最优价值与选入该段再解剩余问题的价值，取二者较大者。

[choose_best](WholeProtection.lean#L430) 对候选处理列表归纳，验证这套递推产生可行最优集合，只须列表包含全部候选，顺序任意。[chosen_repair_optimal 与 chosen_strict](WholeProtection.lean#L472) 将选择器与完整性、候选范围和两个实际成本限制组合。

这里形式化验证的是数学规格与递归参考选择器。证明使用有限集合及经典选择，参考定义可重复访问同一子问题。它未形式化验证 Python 的稀疏状态表、Numba 回溯、平局顺序、JSON 接口、模型训练或实验分数。Python 数值和判分检查另见[无外部依赖的穷举测试](../passage/test_preserve.py)。

## 4．本机重放

与其他模块一样，路径参数分别给出 Lean 4.36.0 的可执行目录和已编译 Mathlib 的搜索路径文件。下面使用 Windows 本机既有路径。其他机器替换这两处即可。若 lean 和 leanchecker 已在 PATH 且 LEAN_PATH 配好，可省略两项参数。

~~~powershell
python -I -S -B -X utf8 next/preserve_lean/verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"
~~~

验证脚本核对换行归一后的 SHA-256、具名声明及公理报告，拒绝未验证的占位证明，在临时目录编译源文件并用 leanchecker 重放目标模块。预期末行为 PASS modules=1 unique_theorems=42 axiom_reports=42。默认只打印记录，不更改已有记录。
