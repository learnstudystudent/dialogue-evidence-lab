# 防守者秘密抽取证据方案时的精确损失

[Lean 源码](HiddenDraw.lean)直接导入[三态动态规划](../packing_lean/README.md)，后者导入[宽度三的配对模型](../isolation_lean/README.md)。假定已有一张非负、文档内的规范基准表，未知真实证据只有一个连续块，至多三项。文中使用同一批有限可行方案 $\mathcal F$，每次抽出的方案都须满足预算。

防守者公布概率分布 $\pi$。对手知道分布，选一个方案 $Y$ 和一张符合起止边际的联合表 $W$，但看不见防守者这一次抽中的 $X$。衡量的是

$$
R(\pi)=\max_{Y\in\mathcal F,\, W}\mathbb E_{X\sim\pi}[V_W(Y)-V_W(X)].
$$

若先看到 $X$ 再决定 $Y,W$，相应数值是 $\mathbb E_X R(X)$，含义不同。两式均为原始质量，除以共同总质量才得到概率差。模型没有涵盖候选池外的真实证据或实际回答质量。

## 一张见证表同时实现整行上界

令 $b$ 为规范基准得分，$I(X)$ 是孤立选中的位置。$\delta_i$ 是两侧相邻双段质量中较小的一个。对固定 $Y$，只把 $I(Y)$ 中的调整量加满至 $\delta_i$。孤立点互不相邻，故调整量满足全部容量约束。任何 $X$ 和 $Y$ 共有的孤立点都从分差中抵消。于是同一张表 $W^Y$ 对所有 $X$ 同时取到

$$
g(Y,X)=b(Y)-b(X)+\sum_{i\in I(Y)\setminus I(X)}\delta_i.
$$

对应证明为 shared_compatible、shared_row 和 expected_row。这个共同见证允许把固定 $Y$ 下关于表的最大值移入期望，因而 $R(\pi)=\max_Y\mathbb E_X g(Y,X)$。每一行能同时取满，互不相同的行可以需要不同的表。

## 攻守两侧各一次动态规划

记 $p_i=\Pr_\pi(i\in I(X))$。攻击方的某一行期望为

$$
b(Y)+\sum_{i\in I(Y)}\delta_i(1-p_i)-\mathbb E_\pi b(X).
$$

row_price 和 packed_attack 证明，用 $\delta_i(1-p_i)$ 作为奖金做一次三态动态规划，就能取到精确值及最优 $Y$。辅助表的双段系数可以为负。真实见证须另取 $W^Y$。

反之，对手以 $\sigma$ 选择行，令 $q_i=\Pr_\sigma(i\in I(Y))$。采用增量 $\delta_i q_i$ 的表 $\overline W^\sigma$ 就是各行见证的平均表，必然可行。防守方只须最大化 $V_{\overline W^\sigma}(X)$。defend_feasible、averaged_score、column_price 和 packed_defend 证明此式。weak_dual 与 dual_certificate 给出任意一对分布的界

$$
\mathbb E_\sigma V_{W^Y}(Y)-\max_X V_{\overline W^\sigma}(X)
\ \le\ \inf_\rho R(\rho)\ \le\ R(\pi).
$$

两个响应各自只需一次预算优化。寻找最优混合分布仍可能需要多轮响应。这里没有形式化一般混合均衡存在性、线性规划求解器或浮点误差。

## 两倍界、严格紧例和零损失

令 $\mu(X)=b(X)+\frac12\sum_{i\in I(X)}\delta_i$。由分差的三角不等式，以及 $g(X,Z)-g(Z,X)=2\mu(X)-2\mu(Z)$，对任一确定方案 $Z$ 有

$$
R(Z)+2\mu(Z)\le 2R(\pi)+2\mathbb E_\pi\mu(X).
$$

risk_plus_midpoint、midpoint_twice 与 packed_midpoint 因此证明，最大化 $\mu$ 的任一确定方案对任意随机防守都保有二倍界。证明使用加倍后的质量，避免整除假设。

**紧例**　四个位置从 0 编到 3，三条相邻双段各有质量 2，其余为零。可选空集或任一单点。所有纯方案的最坏损失都是 2。等概率选择位置 1 或 2 时，最坏期望损失为 1，任何混合策略都不能再低。tight_pure、coin_lower 和 tight_mixed 在有理数上验证这一结论。总质量为 6。

另有两个直接约束。令攻击分布也取 $\pi$，双方独立抽样，得到方差下界 $R(\pi)\ge\sum_i\delta_i p_i(1-p_i)$。对每个具体方案 $X$，选它的最坏表，再在此表上选择最佳对手，得到 $R(\pi)\ge\pi(X)R(X)$。因此混合后为零恰好要求所有正概率纯方案各自为零。详见 variance_lower、atom_lower 与 zero_iff。

## 复核

在工程根目录设置 PowerShell 变量 `$proofEnv` 指向本机 Lean 工具目录后运行

~~~powershell
python -B -X utf8 next/mixed_lean/verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"
~~~

[校验脚本](verify.py)默认在临时目录从头编译 IsolatedGain、Packing、HiddenDraw 三个模块，每个模块都用 leanchecker 重放。追加参数 --all 可一次复核这里和此前全部七个模块。另加 --log 路径可保存记录。环境配置见[工具说明](../packing_lean/README.md)。校验源码哈希时统一 CRLF 为 LF。

[日志](verified.txt)记录了八个模块的检查结果。新模块共 62 个 theorem 声明，含辅助引理和例子。八个模块共 298 个不同全名的 theorem 声明，另检两项双射定义。数量不代表独立原创结论的个数。公理列表仅允许 propext、Classical.choice 和 Quot.sound，亦接受无需公理的证明。
