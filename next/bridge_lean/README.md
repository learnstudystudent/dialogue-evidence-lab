# 有限表对抗检索的加性误差证明

本目录独立核验 [SaddleBridge.lean](SaddleBridge.lean) 的 49 条定理。[verified.txt](verified.txt) 记录 Lean 4.36.0 编译、逐条公理依赖和原生 `leanchecker` 重放。核验无需语料、模型、Python 算法实现或其他项目证明文件。标量域为一般线性有序域，可取有理数或实数。

## 主结论

抽取某一轮的可行完整选择并按该轮输出，抽取前对手知道各轮频率，抽取后看不到实际结果。记这项策略在原问题中的最坏损失为 $U'$，任意固定可行混合策略的最坏损失为 $V'$。当 $N=L^2$，$L,q,G>0$，各正权列长度不超过 $q^2$，并满足下文响应、投影、舍入与跨问题误差条件时，`SaddleBridge.additive` 证明

$$
U'-V' \le \frac{7q}{4L}+\frac2G+2\eta.
$$

取原问题的一项最优混合策略，即得所求加性次优差。证明对任意有限支撑的竞争策略成立，无须先调用极小极大定理。对手如能观察抽样结果再选表，最坏损失定义会改变，此证明不能直接使用。

## 从响应到上下界

`Table R d` 允许每列长度不同，$w_j\ge0$，$\sum_jw_j=1$。记

$$
\langle a,b\rangle=\sum_j w_j\sum_i a_{ji} b_{ji}.
$$

对手第 $t$ 轮的表按列归一化为 $p_t$，同一张表上的可行竞争选择得分为 $c_t$。系统选择的完整覆盖向量为 $x_t$。$z_t,s_t$ 是已舍入的辅助点。$p_*,c_*$ 是针对系统经验混合的最坏固定对手，$x_*$ 是应对对手经验混合的最佳固定系统选择。Lean 记为 `p₀,c₀,x₀`。逐轮只要求

$$
c_*-\langle p_*,z_t\rangle\le c_t-\langle p_t,z_t\rangle,\qquad
\langle s_t,x_*\rangle \le \langle s_t,x_t\rangle .
$$

`step_identity` 将单轮两端损失之差精确分成下列两项和上述两项不等式的左边减右边。后两项均非正。`bridge` 对所有轮求和，`mean_gap` 除以轮数。若

$$
\begin{aligned}
\sum_t\langle p_t-s_t,x_*-z_t\rangle &\le E_z,\\
\sum_t\langle p_*-s_t,z_t-x_t\rangle &\le E_s,
\end{aligned}
$$

则投影后上端 $U=\operatorname{avg}_t(c_*-\langle p_*,x_t\rangle)$ 与下端 $\ell=\operatorname{avg}_t(c_t-\langle p_t,x_*\rangle)$ 满足 $U-\ell\le(E_z+E_s)/N$。

`signed_lower` 把最佳固定选择对每个纯策略的比较按任意概率加权，再交换对策略和轮次的平均。若 $V$ 为竞争混合在投影后问题中的最坏损失，则每个采样场景对该混合的期望损失至多 $V$，于是 $\ell\le V$。此处允许 $\ell<0$，例如只要求可行的外部见证可能用了次优竞争选择。不能将这个原始下端强行当作非负量。

`certificate` 和 `transfer` 只要求两策略各自的投影误差 $|U'-U|\le\eta$ 与 $|V'-V|\le\eta$。两问题的对手集合可以不同。由此推出

$$
\ell-\eta \le V',\quad U'\le U+\eta,\quad
U'-V'\le (E_z+E_s)/N+2\eta .
$$

若另知原损失在 $[0,1]$ 内，`clipped` 给出下端 $\max(0,\ell-\eta)$、上端 $\min(1,U+\eta)$ 和对应差值界。`clipped` 本身无需下端为正。

## 误差常数如何得到

下面均按单个正权列解释，列下标略去。`Trace` 使用累积梯度点 $b_t$、其未舍入投影 $y_t$、更新 $b_{t+1}=b_t+a g_t$ 和固定比较点 $u$。更新从累计量出发，不能把 $b_t$ 替换成上一次舍入输出。`cube_trace` 对逐项截断投影、`simplex_trace` 对 $y_{ti}=\max(0,b_{ti}-\theta_t)$ 且质量为一的阈值投影证明变分条件。证明可补算第 $N$ 个投影用于末项，无须多走一轮响应。

`projection_step_scalar`、`projection_step` 和 `ftrl` 使用势函数

$$
\Phi_t=\|b_t-u\|^2-\|b_t-y_t\|^2
$$

及 $\langle b_t-y_t,y_{t+1}-y_t\rangle\le0$、$\langle b_N-y_N,u-y_N\rangle\le0$。展开平方、按轮相消得到

$$
2a\sum_t g_t\cdot(u-y_t)
\le \|b_0-u\|^2+a^2\sum_t\|g_t\|^2.
$$

| 证明 | 梯度 $g_t$ | 初始 $b_0$ | 步长 $a$ | 初始平方距离上界 | 每轮平方梯度上界 | 累积上界 |
|---|---|---|---|---|---|---|
| `z_exact` | $p_t-s_t$ | 每项 $1/2$ | $q/(2L)$ | $q^2/4$ | $2$ | $3qL/4$ |
| `s_exact` | $z_t-x_t$ | 全零 | $1/(qL)$ | $1$ | $q^2$ | $qL$ |

`round_z` 以 $\hat z$ 表示未舍入点。若 $0\le \hat z_i-z_i\le1/G$ 且 $p,s$ 为概率，替换后增加 $(p-s)\cdot(\hat z-z)\le 1/G$。`round_s` 假设 $s\cdot z\ge\hat s\cdot z$，且舍入后任一前缀质量增加至多 $1/G$。由于命中向量为按长度从短到长排列的一段前缀，替换后增加 $(s-\hat s)\cdot(x-z)\le1/G$。`grid_loss` 合并为每轮至多 $2/G$。`best_shift` 还证明若候选舍入向量的加权平均等于未舍入点，选最高内积者必满足所需内积不等式。

`Column` 列明单列的原始条件。`by_column` 分别把 $N/G$ 加到两项累积界。`weighted_sum`、`cumulative` 和 `rate` 用归一化列权求和，零需求列无需概率或投影条件。最后得到

$$
\frac{3qL/4+N/G+qL+N/G}{N}
=\frac{7q}{4L}+\frac2G .
$$

`projected_gap` 与 `additive` 均从上述条件推出结论。它们没有把累积遗憾上界或待证的平均损失差作为前提。

## 形式化边界

- `additive` 的应用方需保证数据对应合法的有限动作，平均策略确实按轮次抽样，并验证所给响应和最坏损失的含义。没有证明具体动态规划遍历了所有动作。
- `Trace`、`RoundZ`、`RoundS` 描述数学条件。已给出阈值投影、截断和候选重心的充分条件。没有把具体整数代码中阈值搜索、公共平移断点枚举和取整过程逐条翻译成 Lean。
- $\eta$ 是外部投影误差证书的输入。本目录没有构造该投影，也没有验算 Python 的输出、运行代价或后续重加权。
- 对投影前后两个游戏，证明只用最坏损失各自的偏差。不能将仅在某个采样场景测得的均值误差直接作为 $\eta$。

## 独立复核

需要 Python 3、Lean 4.36.0 及匹配的已编译 Mathlib。以下命令从项目根目录执行，路径参数可换成本机环境。`--mathlib-path` 指一个文件，内容为分隔符连接的 Lean 导入目录。若已设置 `LEAN_PATH`，可省略这个参数。若工具已在 `PATH`，可省略 `--lean-bin`。

将 `$proofEnv` 设为已有证明环境的根目录。

```powershell
python -I -S -B -X utf8 next/bridge_lean/verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"
```

[verify.py](verify.py) 统一源文件换行后核对 SHA-256，检查声明列表，拒绝未完成证明、非常规公理及编译警告。在本目录 `.cache` 下建立全新临时目录，编译独立模块并执行 `leanchecker --verbose SaddleBridge`。仅允许标准依赖 `propext`、`Classical.choice`、`Quot.sound`。加 `--log next/bridge_lean/verified.txt` 可重新生成验收日志。原始文件与 CRLF 换行、含中文和空格的副本都已实测重放，日志完全一致。单独改动源文件会触发散列拒绝。
