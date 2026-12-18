# 端点扰动下的混合策略稳定性

[PathStability.lean](PathStability.lean) 独立形式化了从无捷径交替路径到最坏后悔上界的组合证明。Lean 4.36.0 和原生 `leanchecker` 已核验 47 条定理。参见 [重放记录](verified.txt) 和 [复核程序](verify.py)。文中 $D$ 对应代码中的 `d`，路径字段 `D` 另指减弧序列。

## 已核验的结论

固定一个有限的共同候选集合，选择至多 $K$ 个位置，可另有两套问题共用的费用限制。表 $p$ 在合法格 $\Omega$ 上非负且总质量为 1。$V_p(Z)$ 为被 $Z$ **完整包含**的区间质量。系统按概率 $\pi$ 抽取可行选择，对手知道概率，选定表与可行竞争选择后看不到实际抽样。其最坏后悔为

$$
R(\pi)=\max_{p,Y}\bigl(V_p(Y)-\mathbb E_{X\sim\pi}V_p(X)\bigr).
$$

给定下节的双向逐格修正见证，`PathStability.stability` 证明

$$
|R(\pi)-R'(\pi)|\le\min\!\left(1,\frac{c(h,K)D}{2}\right),\qquad
c(h,K)=
\begin{cases}
0 & K=0,\\
1 & K>0,\ h=1,\\
K & K>0,\ h=2,\\
K+1 & K>0,\ h\ge3 .
\end{cases}
$$

若两边分别有达到最小值的可行策略，`optimum_stability` 给最优值之差同一上界。形式证明对一般线性有序域有效。宽度按应用要求取 $h\ge1$。

## 哪些输入需由书面论证提供

从[原始端点模型](../scaling_audit/README.md)应用本模块时，$D=\lVert a-a'\rVert_1+\lVert b-b'\rVert_1$。以下三步在 Lean 模块之外完成。

1. **修正流存在并可分解。** 对任一源表，在同文档全带状合法格的左右端点图上求最小总弧流量的修正。正向增弧无限容量，反向减弧容量为源格质量。须保证得到合法目标表，消除正流环，分解为有限条简单交替路径，且各非负路径质量之和为 $D/2$。这一总量来自两组端点净余量的正部之和。需交换两侧再做一次。形式模块不构造该网络，也不从端点数据计算 $D$。
2. **合法带与无捷径。** 位置可用互不重叠的连续整数段表示不同文档。每条路径留在同一文档。合法区间满足 $l\le r<l+h$。对路径中任意较早增弧 $i$ 和较晚增弧 $j$，$[l_i,r_j]$ 不合法。若合法，最小流量的子路径就能用一条无限容量增弧替换。任意删格可能破坏这一前提。简单性还给出同号弧左端互异，且没有同一格同时增减。
3. **可行域与极值。** 同一有限索引 `act` 给出两套问题共同的可行选择。`Peak` 要求上界可达，表集合本身可用任意类型作索引。取最优值的版本另需达到最小值的策略。原问题可用有限选择与紧致表多面体说明极值存在。这里没有形式化紧致性论证或三档系数的取等构造。

`Flow` 是逐格等式。对源表 $p$ 存在**一张**共同目标表 $q$，令第 $t$ 条路径在格 $c$ 的正负弧出现次数为 $P_t(c)$ 和 $D_t(c)$，则

$$
q_c-p_c=\sum_t\lambda_t\bigl(P_t(c)-D_t(c)\bigr),
\qquad \sum_t\lambda_t=D/2 .
$$

`Repair` 对每张源表要求这种见证，并要求 $\lambda_t\ge0$。没有把某项选择的得分变化、路径单调性、振幅上界或端点项抵消设为输入。目标表不能随 $X,Y$ 改变。

## 单条路径为何不能直接用 K+1

`Path` 将增弧 $P_i$ 和减弧 $D_j$ 分开，按各自出现顺序从 0 编号。数量分别为 $m,n$，首弧、尾弧是否为减弧记为 $a_0,b_0\in\{0,1\}$。令 $e=a_0+b_0$，于是 $n+1=m+e$。内部减弧 $D_{a_0+i}=[l_{i+1},r_i]$。`drift` 记录完整命中的增弧数减去完整命中的减弧数，记作 $w_Z$。

**反例已通过内核验证。** `counterexample` 使用 $h=3,K=2$ 和零基坐标。

| 弧 | 按出现顺序 |
|---|---|
| 增弧 | $[5,6], [4,4], [2,2], [0,1]$ |
| 减弧 | $[5,5], [4,6], [2,4], [0,2], [1,1]$ |

交替次序由减弧开始并由减弧结束。$X=\{1,5\}$ 得 $w_X=-2$，$Y=\{2,4\}$ 得 $w_Y=2$，故振幅达到 $4=K+2>K+1$。这条路径净减少一个单位，本身不能代表两张归一化表之间的全部修正。

| 已验定理 | 证明内容 |
|---|---|
| `local_direction`、`no_turn`、`monotone_path` | 从相邻增弧和跨两步的无捷径条件推出左右端点同向，方向不能反转。 |
| `rising_between`、`one_unpaired`、`pair_around_miss`、`rising_swing` | 升序时，每个命中的增弧除首个外可与前一个内部减弧配对。若有未覆盖的增弧，以缺口为界，左侧向右配、右侧向左配，得到 $w_Y\le0$。若全部覆盖则 $m\le K$，负项最多 $n=m+e-1$ 个。 |
| `falling_pair`、`path_amplitude` | 降序时命中的内部减弧强制覆盖前一个增弧，仅两端可多出 $e$ 个负项。同号弧左端各异，任一选择命中的同号弧数至多 $K$。综合两种方向得到 $\lvert w_Y-w_X\rvert\le K+e$，包括无增弧的情形。 |
| `singleton_length`、`singleton_bound` | 宽度一时相邻弧共用端点就会重复同一格，故非空路径恰有一条弧。 |
| `neighbor_two`、`long_uniform`、`dual_touches`、`double_bound` | 宽度二时相接弧恰好一长一短，所有增弧长度类型相同。必要时交换正负并将首端标记换成 $1-a_0$。若存在对角端弧，长弧朝该端一一配对。两端皆长则用零端点项的缺口配对。由此得到 $K$ 界，无需输入全图是链的结论。 |

## 从逐格修正到最坏后悔

`flow_value` 对任意格函数交换有限求和。取常数 1，依据源、目标表各自归一化，`conserved` 和 `endpoint_average` 推出

$$
\sum_t\lambda_t(m_t-n_t)=\sum_t\lambda_t(1-e_t)=0,
\qquad
\sum_t\lambda_t e_t=D/2.
$$

取完整覆盖指示函数，`flow_score` 给出 $V_q(Z)-V_p(Z)=\sum_t\lambda_t w_Z(t)$。宽度至少三、正预算时，`calibrated` 先把单路径界写成 $(K+1)+(n_t-m_t)$，`cancellation` 再消去带符号的第二项。其余档位的调整项为零。`comparison_bound` 因而对每一对纯选择给出单向差界。`gain_bound` 按概率取期望，`peak_oneway` 用同一修正表比较最坏对手，交换方向后得到绝对值界。`peak_bounds` 另从非负归一化表以及共同可行选择推出后悔在 $[0,1]$ 内。

## 独立复核

依赖 Python 3、Lean 4.36.0 和匹配的已编译 Mathlib。从项目根运行，必要时更换本机路径。`--mathlib-path` 的参数是存放 Lean 导入路径列表的文本文件。若已配置 `LEAN_PATH` 和可执行程序的 `PATH`，可省略两个路径参数。

将 `$proofEnv` 设为已有证明环境的根目录。

```powershell
python -I -S -B -X utf8 next/stability_lean/verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"
```

`verify.py` 核对 LF 归一化的 SHA-256、声明数和公理依赖，在本目录 `.cache` 下的全新临时目录编译，设置 Lean 线程上限为 2，执行 `leanchecker --verbose PathStability` 原生重放。允许的标准依赖仅为 `propext`、`Classical.choice` 和 `Quot.sound`。加 `--log next/stability_lean/verified.txt` 可重建日志。已额外复验 CRLF、含空格及中文的路径，结果与原始日志一致，单独改动源码会被散列检查拒绝。
