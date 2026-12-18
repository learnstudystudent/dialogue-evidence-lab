# 全零掩码下的联合命中判据

[ZeroMask.lean](ZeroMask.lean) 中的 `ZeroMask.joint_iff` 验证了全零掩码对应的语义。给定有限页面全集 $U$ 和检索结果 $X,Y\subseteq U$，组族 $F$ 非空，各组为 $U$ 的非空子集，并集为 $U$，允许冗余。命中表示检索结果完整包含至少一组。

全零条件 `NoLeast` 表示按集合包含关系没有最小组，即 $\forall G\in F,\ \exists H\in F,\ G\not\subseteq H$。这允许存在多个极小组。本模块只验证这一语义下的判据，未验证位串编码器。

**结论**　存在同一个满足全零条件的合法组族，使 $X$ 命中且 $Y$ 未命中，当且仅当

$$
X\setminus Y\ne\varnothing\quad\land\quad
\bigl(|U\setminus Y|\ge2\ \lor\ (|X|\ge2\ \land\ |U|\ge3)\bigr).
$$

- 必要性由 `necessary` 证明。取 $G\subseteq X$ 的命中组，$G$ 中必有一页 $i$ 不在 $Y$。若 $U$ 只缺这一页未被 $Y$ 检出，则所有组都含 $i$。全零条件保证每组都还有另一页。因此 $|X|\ge2$。再取 $G\not\subseteq H$ 的组 $H$，它是 $U$ 的真子集且至少含两页，故 $|U|\ge3$。
- 充分性由 `certify` 和 `sufficient` 证明。选 $i\in X\setminus Y$。若 $U\setminus Y$ 另有 $j$，取两组 $\{i\},\{j\}$。另一种情形下取 $a\in X\setminus\{i\}$ 和 $b\in U\setminus\{i,a\}$，取两组 $\{i,a\},\{i,b\}$。两组互不包含，第一组被 $X$ 包含，两组均未被 $Y$ 包含。加入 $U$ 即可保证覆盖。

Lean 只需假设 $X\subseteq U$。判据成立时 $|U|\ge2$ 自动成立，$Y$ 在全集外的页面也不影响命中判断。

## 复核

使用 Lean 4.36.0、配套编译的 Mathlib 和 Python 3.10 以上版本。在本目录运行以下命令，环境变量 `LEAN_BIN` 指向含 `lean` 和 `leanchecker` 的目录，`MATHLIB_PATH_FILE` 指向保存 Mathlib 及其依赖绝对搜索路径列表的文本文件。

```powershell
python verify.py --lean-bin "$env:LEAN_BIN" --mathlib-path "$env:MATHLIB_PATH_FILE" --log verified.txt
```

若已配置 PATH 和 LEAN_PATH，可直接运行 `python verify.py`。[核验程序](verify.py) 在空临时目录编译，检查四项公理报告，只允许 `propext`、`Classical.choice` 和 `Quot.sound`，随后执行 `leanchecker --verbose ZeroMask`。源码散列和本次核验结果见 [verified.txt](verified.txt)。
