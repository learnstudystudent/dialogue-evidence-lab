# 已知完整并集时，受限区间表示有多少种

[PathBudget.lean](PathBudget.lean) 引用 [VisibleRoof.lean](../roof_lean/VisibleRoof.lean) 中的可识别性和上包络双射。这里计算的是能在所有允许查询上互相区分的命中语义数量。同一组答案允许有多个原始标注族。

## 非空族与已知并集

设查询域 $A$ 向下封闭，文档全集 $U=[1,n]$ 且 $n\ge1$。要求原始证据族非空、每个组非空、所有组都在 $U$ 内，并且并集恰好为 $U$。允许冗余组。只要求可查极小组是文内非空连续区间。

`full_iff_visible` 对任意非空有限全集给出构造。若某一可查极小组存在，在候选表示中加入全集 $U$ 即可补全并集。该组已经能使任何包含 $U$ 的查询命中。若 $U$ 不可查，由向下封闭性可知任何允许查询都不会包含 $U$，加入它仍然不改变答案。

若可查极小组为空而 $U$ 可查，原始族非空意味着查询 $U$ 一定命中，与空投影矛盾。`realized_iff` 和 `flat_realized_iff` 将该结论应用于区间上包络。空投影对应 $e_i=i-1$（$1\le i\le n$），它恰好在 $U$ 不可查时可实现。其余合法包络全部可实现。

## 递推与证明

令 $c_j$ 为位置 $j$ 在允许查询域中的最远合法终点，若单点不可查则取 $j-1$。令 $W(m,i,p)$ 表示已完成 $i$ 个位置、上一高度为 $p$、还需填写 $m$ 个位置时的后缀数。根状态是 $(n,0,0)$。

$$
W(0,i,p)=1,\qquad
W(m+1,i,p)=\sum_{d=\max(i,p)}^{c_{i+1}} W(m,i+1,d).
$$

空求和取零。`ways` 实现该递推。`mem_paths` 证明有限枚举包含所有且仅有合法的后缀，`children_disjoint` 证明不同下一高度对应的分支互斥，`paths_card` 证明递推值与枚举基数相同。后缀以函数表示，在规定长度后保持最后的值，避免相同有限路径因尾部不同而被重复计算。

`good_iff_profile` 把根状态的局部约束与完整上包络约束逐一对应。`profile_card` 和 `realized_card` 分别用 Lean 的 `Fintype.card` 给出无额外并集要求时的编码数和已知完整并集时的编码数

$$
N_{\mathrm{all}}=W(n,0,0),\qquad
N_{\mathrm{full}}=W(n,0,0)-\mathbf{1}\{U\in A\}.
$$

后一式要求 $n\ge1$。对任一具体查询域，给 `ways` 的输入是终点上限函数。对抽象许可谓词，Lean 中的 `limit` 采用经典逻辑。已知允许至多 $k$ 个位置时，`limit_budget` 推出 $c_i=\min(n,i-1+k)$，`profile_card_budget` 和 `realized_card_budget` 将可执行的 `budgetCount` 和 `fullBudgetCount` 与相应 `Fintype.card` 联系起来。

| 文档长度 | 最多查询项数 | 全部合法序列 | 原始族非空且并集完整 |
|---:|---:|---:|---:|
| 5 | 0 | 1 | 1 |
| 5 | 1 | 32 | 32 |
| 5 | 2 | 89 | 89 |
| 5 | 5 | 132 | 131 |

源文件末尾使用 `#guard` 核对上述关键取值。一般证明独立于这些检查。`ways` 直接使用递归求和，没有缓存子问题。运行时间、整数序号的编码与解码、真实标注中的命中频率均不在此模块的证明范围内。

## 复核

在本目录运行下列命令。`$proofEnv` 指向本机 Lean 4.36.0 及预编译 Mathlib 路径清单所在目录。

~~~powershell
python -B -X utf8 verify.py --lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt" --log verified.txt
~~~

[verify.py](verify.py) 校验上游源码的 SHA-256，将两个模块复制到独立临时目录，从源码编译，并分别用 leanchecker 重放。上游模块有 44 份公理报告，新增模块的 32 个定理逐项检查公理依赖。成功日志见 [verified.txt](verified.txt)。上游的逐项检查脚本见 [roof_lean/verify.py](../roof_lean/verify.py)。
