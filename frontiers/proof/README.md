# 共享证据组族下两份排名的最大效用差

[Coupled.lean](Coupled.lean) 中的 `Coupled.sharp` 和 `Coupled.sharp_real` 证明了 [coupled.py](../comparison/coupled.py) 中 `upper` 所用的公式。前者适用于线性有序交换加群，后者是实数实例。

取有限集 $U$，$1\le s\le |U|$。每个证据组均为 $U$ 的子集，大小至少为 $s$，组族 $F$ 的并集为 $U$。允许组间包含和冗余。两份自然数排名 $a,b$ 可以并列，缺失项可统一赋末位秩。效用 $w$ 只需在各排名实际出现的秩上分别非增。记 $h_r(F)=\min_{G\in F}\max_{i\in G}r(i)$。

$$
\max_F\big[w(h_a(F))-w(h_b(F))\big]
=\max_{i\in U}\big[w(\max(a_i,a_{(s)}))-w(b_i)\big].
$$

`cutoff_le_iff` 证明 $a_{(s)}\le t$ 当且仅当至少 $s$ 个项目的秩不大于 $t$，并列项目逐项计数。两份排名共用同一组族。参数 `exactSize = true` 额外要求至少一组恰有 $s$ 项，两种口径均达到同一最大值。

1. `upper` 在 $a$ 最早完成的组中取 $b$ 排名最靠后的项目 $i$。此时 $h_a(F)\ge\max(a_i,a_{(s)})$ 且 $h_b(F)\le b_i$，得到逐族上界。
2. `support`、`pair_lower` 和 `attained` 对最大化右端的 $i$ 选取包含它的 $s$ 元组 $S$，使组内所有 $a$ 秩都不超过 $\max(a_i,a_{(s)})$。取 $F=\{S,U\}$，两组均含 $i$，故 $h_b(F)\ge b_i$，而 $h_a(F)$ 不超过上述阈值。结合上界即得等号。若 $s=|U|$，组族自动合并为单组。

独立引理 `swap_obstruction` 证明实数项权共享一个阈值时，若配对 $(1,2)$ 和 $(3,4)$ 都通过，重配后的 $(1,3)$ 和 $(2,4)$ 就不可能同时低于阈值。两边的总分完全相同。

这里验证了公式和证书构造。固定全部组大小与项目出现次数的 `upper_degrees`、Python 程序与数据处理均未形式化。

## 复核

在本目录使用本机 Lean 4.36.0、已编译的配套 Mathlib 和 Python 3.10 以上版本执行以下命令。

```powershell
$proofenv = 'C:/local/lean-env'
python verify.py --lean-bin "$proofenv/lean-4.36.0-windows/bin" --mathlib-path "$proofenv/path.txt" --log verified.txt
```

其他机器可将 `lean` 与 `leanchecker` 放入 PATH，把配套 Mathlib 的绝对搜索路径列表放入 LEAN_PATH，然后运行 `python verify.py`。程序在空临时目录仅复制本模块源码，编译后检查七项公理报告，仅接受 `propext`、`Classical.choice` 和 `Quot.sound`，随后执行 `leanchecker --verbose Coupled`。本机记录见 [verified.txt](verified.txt)。
