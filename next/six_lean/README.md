# 六位置反例与随机策略的精确权衡

[定理入口](SixFrontier.lean) · [证书生成器](generate.py) · [校验脚本](verify.py) · [编译与重放记录](verified.txt) · [纸笔推导](../mixed/BOUNDARY.md)

一次只能选少量上下文时，选中整个证据块才算得到这块的权重。防守者向对手公开方案分布 $\pi$，实际抽到的方案是 $X$。对手选定一个可行方案 $Y$。未知表 $W$ 非负，每个格子表示一个连续区间的质量，起止边际固定，宽度不超过 $h$。两方得分采用同一张表。

- 真实目标 $R$ 要求对手在看见抽样结果前选定 $Y$ 和一张表 $W$。
- 逐对目标 $\bar R$ 允许固定 $Y$ 后，给每个可能的 $X$ 单独选一张 $W_X$。这可能把无法同时实现的损失加在一起。

记 $V_W$ 为完整覆盖得分，两个损失分别是
$$
R(\pi)=\max_{Y,W}\mathbb E_X[V_W(Y)-V_W(X)],\qquad
\bar R(\pi)=\max_{Y,(W_X)}\mathbb E_X[V_{W_X}(Y)-V_{W_X}(X)].
$$

## 已经核验的结论

下表的一串数字逐项给出六个起点或终点。重复位置表示多个单位质量。所有位置费用相同，最多选 $K$ 个，空方案允许。总质量是 6，若要换算成概率差，所有损失还需除以 6。

| 宽度 | 起点 | 终点 | $K$ | $q$ | 最小 $R$ | 最小 $\bar R$ | 任一逐对最优策略的 $R$ |
|---|---|---|---:|---:|---:|---:|---:|
| 4 | 112344 | 234456 | 2 | 6 | $5/6$ | $6/7$ | $6/7$ |
| 5 | 122345 | 224566 | 3 | 3 | $2/3$ | $3/4$ | $3/4$ |
| 至少 6 | 112244 | 244566 | 3 | 5 | $4/5$ | $5/6$ | $5/6$ |

**每个逐对最优策略都严格劣于真实最优。** 这三组数据的全部随机策略还满足
$$
R\ge(q-1)/q,\qquad R\le\bar R,\qquad qR+\bar R\ge q.
$$
两端点 $((q-1)/q,1)$ 与 $(q/(q+1),q/(q+1))$ 都能达到。在它们之间任意比例地混合两种策略，得到两坐标都精确线性变化的线段。若限制逐对损失 $\bar R\le u$，当且仅当 $u\ge q/(q+1)$ 可行，此时
$$
\min_{\pi:\,\bar R(\pi)\le u}R(\pi)=\max\{(q-1)/q,\ 1-u/q\}.
$$

这些数值针对表中的具体实例。它们说明每个 $h\ge4$ 都存在失败的例子，未断言其他实例的损失也遵循该公式，亦未声称六个位置是最小规模。宽度至多三的[共同见证](../mixed_lean/README.md)和五位置的[已知分布反例](../boundary_lean/README.md)在其他模块分别复核。

## 如何核验任意实数表

这份形式化直接使用任意线性有序域，包括实数。所有概率或区间质量允许为实数。证书里的有限整数表用于证明下界，不需要把所有实数表先分解成有限张整数表。

**上界由运输对偶给出。** 固定对手 $Y$，真实目标用整个策略的加权分差系数 $C_{ij}$。逐对目标则针对每个抽样方案分别取分差系数。验证行势 $u_i$、列势 $v_j$ 满足所有允许位置上的 $C_{ij}\le u_i+v_j$。由于 $W_{ij}\ge0$，起止边际分别为 $a,b$，直接有
$$
\sum_{ij}C_{ij} W_{ij}
\le \sum_i u_i a_i+\sum_j v_j b_j .
$$
生成器通过搜索整数匹配提出势函数。Lean 对每个可行对手独立检查所有不等式。证明只使用弱对偶，既不依赖生成器找到了最佳势函数，也不假设 Python 的列举完整。

**下界用可行表逐列作证。** 在纸笔稿的编号下，$A_t$ 表示选定真实表和最佳对手得到的一行，$G_Y$ 表示固定对手、可分列选表时的一行。Lean 对每个分列项直接提交一张合法表，只需取得所需下界。三例对应
$$
A_3+A_4+4A_{14}+G_{24}\ge 6,\qquad
A_3+A_5+A_{10}+G_{245}\ge 3,\qquad
A_1+A_7+3A_{18}+G_{234}\ge 5.
$$
每个式子对每一列成立，含不足 $K$ 项的列。按任意概率加权即得 $qR+\bar R\ge q$。另有一组只含真实表的行，证明 $qR\ge q-1$。若 $\bar R=q/(q+1)$，第三个不等式强制 $R\ge q/(q+1)$，结合 $R\le\bar R$ 便得等号。

## 对应的 Lean 文件

| 文件 | 核验内容 | theorem 声明 |
|---|---|---:|
| [SixSpec](SixSpec.lean) | 证书格式与有限检查。六位掩码的最低位对应位置 1。每张表按行用每格 3 位存储。每对行列势共 12 项，每项 6 位，偏移 32。 | 0 |
| [SixData](SixData.lean) | 整数边际、两端混合、可行见证、运输势。accepted4、accepted5、accepted6 用内核计算验证。 | 3 |
| [SixTransport](SixTransport.lean) | 真实联合表、覆盖差、运输上界、见证转换。核心为 transport_bound、common_price、separate_prices、base_row 和 wall_row。 | 18 |
| [SixPolicy](SixPolicy.lean) | 任意有限分布，允许同一方案重复出现。common_lower、tradeoff、endpoint_common 和 endpoint_separate 连接原对偶界与候选分布。 | 20 |
| [SixFrontier](SixFrontier.lean) | all_widths 与 gap_for_every_width 覆盖全部宽度。every_optimizer_fails、segment、feasible_iff、optimal_limit 为主结论。all_width_witness 给出等号处确实达界的联合表。mask_hit、mask_size 和 mask_complete 核对连续覆盖、基数和全部方案。 | 36 |

两个目标在 Lean 中以所有可能收益差的上界谓词 Common、Separate 表述。Exact 同时证明该策略的两种值都是最小上界。对权衡线段另证两个极值均有实际见证。有效策略是有限个“方案、概率”对，所有非负概率之和为 1。每个可行集合都可编码，故包括全部六位置策略。机器证明使用直接给出的策略与表，表在纸笔稿中按字典序的序号只用于读者对照，不属于证明所依赖的假设。

## 重放

设 PowerShell 变量 `$proofEnv` 指向 Lean 4.36.0 和配套 Mathlib 的工具目录，在工程根目录运行

~~~powershell
python -B -X utf8 next/six_lean/verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"
~~~

若已能在命令行运行 lean 与 leanchecker，且 LEAN_PATH 有效，可省去两个参数。需要 Python 3.10 或更新版本。[脚本](verify.py)在新的临时目录重新生成 SixData.lean，检查与源码一致，按依赖顺序逐个编译，核对公理报告并用 leanchecker 重放五个模块。可选 --log 参数仅在全部成功后写日志。文件哈希统一 CRLF 为 LF。无需本地模型或原始语料。

本目录独立复核五个模块、77 个 theorem 声明，含辅助引理和数据校验。标准公理仅允许 propext、Classical.choice、Quot.sound，不使用外部原生代码作证明。前九模块仍可从[另一个入口](../boundary_lean/verify.py)以 --all 单独重放。证明范围不含 Python 实现或实际检索质量。
