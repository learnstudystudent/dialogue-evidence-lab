# 同一证据组族下的命中与未命中

[JointRole.lean](JointRole.lean) 回答一个存在性问题。已知有限页面全集 $U$、两份检索结果 $X,Y\subseteq U$ 和一种页面标记，是否有同一个合法证据组族 $F$ 使 $X$ 命中而 $Y$ 未命中？

合法组族由 $U$ 的非空子集组成，并集恰为 $U$，允许冗余组和组间包含。命中表示检索结果完整包含至少一组。以下两条定理**分别**固定一种标记。

## 必要页

已知 $M$ 恰为所有组的交集。`JointRole.joint_iff` 证明，所求组族存在，当且仅当

$$
M\subseteq X\quad\land\quad X\setminus Y\ne\varnothing
\quad\land\quad (M\not\subseteq Y\ \lor\ |U\setminus Y|\ge 2).
$$

若 $Y$ 未命中，每一组都须含 $Y$ 未检出的页面。如果只缺一页，这页便属于每组，必在 $M$ 中。反向取 $U$、$X$ 以及每个 $j\in U\setminus M$ 对应的 $U\setminus\{j\}$ 为组。最后一个条件保证每组都有页面落在 $Y$ 外，因而都非空。分别删除每个非必要页保证交集恰为 $M$。

## 充分页

已知 $P=\{i:\{i\}\in F\}$，假设 $P\subseteq U$，且当 $|U|=1$ 时 $P=U$。`JointRole.single_joint_iff` 证明，所求组族存在，当且仅当

$$
X\setminus Y\ne\varnothing\quad\land\quad Y\ne U
\quad\land\quad Y\cap P=\varnothing
\quad\land\quad (|X|\ge 2\ \lor\ X\cap P\ne\varnothing).
$$

若 $X$ 仅有一页仍能命中，该页必须是充分页。反向取 $U$、$X$ 和 $P$ 中每一页的单元素组。若 $X$ 为单元素组，最后一个条件保证它已包含在指定的单元素组中。若 $U$ 为单元素组，前提同样保证不会添加未标记的充分页。保留的条件 $Y\ne U$ 也可以从 $X\subseteq U$ 和 $X\setminus Y\ne\varnothing$ 推出。

两条 Lean 定理的参数均采用有限集。证明只用到 $X\subseteq U$ 和充分页部分列出的额外前提。$U$ 非空由存在命中或集合差非空推出，第一条中的 $M\subseteq U$ 由 $M\subseteq X\subseteq U$ 推出。$Y$ 在 $U$ 之外的元素不会影响命中。

## 复核

在本目录使用本机 Lean 4.36.0、配套 Mathlib 和 Python 3.10 以上版本运行

```powershell
$proofenv = 'C:/local/lean-env'
python verify.py --lean-bin "$proofenv/lean-4.36.0-windows/bin" --mathlib-path "$proofenv/path.txt" --log verified.txt
```

也可设置好 PATH 中的 `lean` 与 `leanchecker`，并将配套 Mathlib 的绝对搜索路径列表放入 LEAN_PATH 后运行 `python verify.py`。[核验程序](verify.py) 在空临时目录重新编译此模块，检查六项公理报告，只允许 `propext`、`Classical.choice` 和 `Quot.sound`，再运行 `leanchecker --verbose JointRole`。实测记录和源码散列见 [verified.txt](verified.txt)。
