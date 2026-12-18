# 确认字段最优性证书的可靠性

本目录证明 [engine/confirm.py](../../engine/confirm.py) 所用**数学证书条件**足以推出最优。没有形式化 Python 解释器、最大流算法、输入解析或实现等价性。证明覆盖有理数计价和有理数测试权重，方程与响应可以取一般域或实数。

## 证书条件与结论

字段集合 `A` 以不重复列表表示，每个字段至少有一个私有动作。确认某字段表示删除该字段的私有动作，仍可在它上面执行共享动作。充分性 `Sufficient` 要求每个剩余合法测试的两侧输出在所有目标坐标完全相等。[Hitting.lean](Hitting.lean) 的 `sufficient_iff` 证明此条件等价于每条允许的非零带标记链都在某个已确认字段上使用了私有事件。证明从 [marked](../marked/README.md) 的原方程结论出发，适用于任意向下封闭的允许族。

[Sound.lean](Sound.lean) 的 `Accepted` 要求以下六项。

1. 待确认字段合法且无重复。
2. 选定字段的总价等于证书标价。
3. 每条允许的非零带标记链均被截断。
4. 每个加权测试的权重为正，测试合法且方程两侧至少一个目标输出不同。
5. 每个私有字段所承受的测试权重总和不超过其价格。一次测试只在实际包含该字段私有动作时计入这份权重。
6. 测试权重之和等于证书标价。

[Packing.lean](Packing.lean) 中 `Confirm.lower` 证明任意充分集合 `B` 必须命中每个真实区分测试。因此对测试与字段交换有限求和次序，有

```text
∑ 测试权重 ≤ ∑_{j∈B} ∑_{私有使用 j 的测试} 测试权重 ≤ ∑_{j∈B} cⱼ。
```

两个价格等式让选定字段达到此下界。`Confirm.sound` 给出充分性、最优性、标价正确及对任何其他合法充分集合的价格下界。`Confirm.independent_sound` 将允许族取为所有逆拓扑有序组，并显式使用原方程唯一解。选取不并列的共同拓扑次序即可表示不同站点独立组合。实数响应实例见 [RealConfirm.lean](RealConfirm.lean)。

非零链在所有动作同时执行时可能遇到抵消。`Confirm.shrink` 证明任意允许的非零带标记链都含有真实区分子测试，缩小不会增加任何私有字段的占用。证书直接核验最终测试的真实响应，不需要信任搜索路径或最大流求解器。

## 清洁复验

```powershell
$proof = 'C:/local/lean-env'
python verify_confirm.py --lean-bin "$proof/lean-4.36.0-windows/bin" --mathlib-path "$proof/path.txt" --log replay-confirm.txt
```

在本目录使用 Lean 4.36.0。其他机器可替换二进制目录及写有 Mathlib `LEAN_PATH` 的文本路径。省略 `--mathlib-path` 时只验一般域。脚本从 [field](../field/FieldCriterion.lean) 和 [marked](../marked/README.md) 取所需源文件，在全新临时目录编译，并逐模块用显式模块名运行 `leanchecker --verbose`。源码哈希、公理及重放见 [replay-confirm.txt](replay-confirm.txt)。
