# 极小化最坏后悔值时，哪些分支必须保留

[RegretBranch.lean](RegretBranch.lean) 在非空有限候选类上证明分支选择条件和中点选择的近似保证。每个候选 $X$ 有基础奖励 $L(X)$ 和有限特征集 $I(X)$，特征权重 $\delta_i\ge0$。记 $w(S)=\sum_{i\in S}\delta_i$。给定两候选的最坏分差和对手的最大优势

$$
g(Y,X)=L(Y)-L(X)+w(I(Y)\setminus I(X)),
\qquad R(X)=\max_Y g(Y,X).
$$

目标是最小化 $R$。这一抽象模型可以接收[短区间模型](../isolation_lean/README.md)的规范分数、孤立点和相邻权重下界。本模块独立定义上述 $g$，并不导入其他 Lean 模块。

## 1. 严格改进必需多少特征权重

搜索节点要求 $T\subseteq I(X)$。设 $X_0$ 为节点内最大化 $L$ 的候选，$Y_0$ 是其最坏对手。对手可来自整个候选类。令 $D=I(Y_0)\setminus I(X_0)$。`saving_bound` 证明

$$
w(D\cap I(X))
\ \ge\ R(X_0)-R(X)+L(X_0)-L(X).
$$

理由是即使更换候选，旧对手 $Y_0$ 仍可参与比较。$D$ 中没有被 $X$ 取到的特征仍为这个对手贡献优势。

如果需要严格改进当前上界 $B\le R(X_0)$，那么节点内任意 $R(X)<B$ 的候选都必须满足

$$
w(D\cap I(X))>R(X_0)-B.
$$

`required_mass` 和 `branch_all` 证明这类候选至少包含 $D$ 中一个正权特征。如果 $w(D)\le R(X_0)-B$，`prune` 直接排除整个节点。

## 2. 允许只保留一部分分支

取 $J\subseteq D$。如果被略去的权重满足

$$
w(D\setminus J)\le R(X_0)-B,
$$

则所有严格改进者都包含 $J$ 中至少一个正权特征。`branch_restricted` 给出具体特征的存在性，`branch_iff` 证明以下两件事等价。

- 当前节点中存在严格改进者。
- 某个正权特征 $i\in J$ 对应的子节点 $T\cup\{i\}$ 中存在严格改进者。

这里 $i\notin T$，所以约束集合严格增大。子节点之间允许重叠。遗漏质量可以等于阈值，因为目标是严格改进。如果搜索需要枚举所有并列最优解，不能原样套用这个判断。

`branch_with_ceiling` 还放宽了求解条件。$X_0$ 只需要满足节点约束，$Y_0$ 可以是任意对手，$U$ 是节点内全部 $L(X)$ 的已证上界。此时将遗漏质量阈值换成 $L(Y_0)-U+w(D)-B$，仍能保留每个严格改进者。当右侧为负时，这个证书不能支持省略分支。

## 3. 中点选择与第二种剪枝条件

定义 $\mu(X)=L(X)+w(I(X))/2$。`midpoint_bound` 对**任意**中心候选 $C$ 和比较候选 $X$ 证明

$$
R(C)+2(\mu(C)-\mu(X))\le 2R(X).
$$

其关键是 $I(Y)\cup I(C)\subseteq (I(Y)\cup I(X))\cup(I(C)\setminus I(X))$。对两边求非负权重并整理，得到

$$
g(Y,C)+2(\mu(C)-\mu(X))\le g(Y,X)+g(C,X).
$$

取 $C$ 的最坏对手即得所求。若 $C$ 最大化 $\mu$，则 $R(C)\le2R(X)$ 对所有 $X$ 成立。若另有节点中点上界 $M$，只要 $2B\le R(C)+2(\mu(C)-M)$，整个节点都不能严格改进 $B$。对应定理是 `midpoint_factor_two` 和 `midpoint_prune`。

## 4. 两倍因子在抽象类上不能统一缩小

取 $0<\varepsilon<1/2$，两个特征的权重均为 2。

| 候选 | 特征集 | 基础奖励 | 中点 | 最坏后悔 |
|---|---|---:|---:|---:|
| 0 | $\varnothing$ | $2+\varepsilon$ | $2+\varepsilon$ | $2-\varepsilon$ |
| 1 | $\{1\}$ | 1 | 2 | $1+\varepsilon$ |
| 2 | $\{1,3\}$ | 0 | 2 | $2+\varepsilon$ |

候选 0 是唯一的中点最大者，候选 1 的后悔最小。两者比值随 $\varepsilon$ 从正侧趋向零而趋向 2。`factor_sharp` 形式化了对每个有理数 $q<2$ 都能选取有理数 $\varepsilon$，使该比值严格大于 $q$。此例针对抽象特征类。若应用对奖励和特征集之间施加额外结构，需要另证该例可以实现。

## 范围与复核

这里证明了分支条件、阈值和存在性。没有形式化程序控制流、实际对手求解器、浮点数比较误差、运行时间或工业收益。一般结论在线性有序域上成立，紧性示例使用有理数。

在本目录下令 `$proofEnv` 指向 Lean 4.36.0 及配套 Mathlib 路径清单所在目录，运行

~~~powershell
python -B -X utf8 verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log verified.txt
~~~

[verify.py](verify.py) 在独立临时目录中编译，逐项检查 `RegretBranch.Game` 的 28 个定理，仅允许 `propext`、`Classical.choice` 和 `Quot.sound`，最后由 leanchecker 重放。成功记录见 [verified.txt](verified.txt)。
