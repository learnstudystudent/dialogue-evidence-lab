# 删除历史响应、真值窗口与逐实例最少询问

单槽历史是 `List (Option α)`。Lean 中最新位置编号为 0，沿历史向前依次递增。`none` 表示这一步不写，`some a` 记录一次写入。删除至多 `k` 个不同位置后，只显示剩余最新写入的原位置与标签，全部为空则显示 `none`。同一标签在不同位置可区分。

[engine/window.py](../../engine/window.py) 的外部数组按最旧到最新排列。与 Lean 对照时须反转历史，并将位置、分数和询问编号都按 `i ↦ length−1−i` 统一转换。形式化没有对 Python 源码进行机械等价验证。

## 结论

1. [Deletion.lean](Deletion.lean) 中 `Window.signature_iff` 证明所有允许删除下的响应一致，当且仅当两边携带位置的前 `k+1` 个非空写入一致。有几项就取几项。这个方向不需要历史等长。
2. [Prefix.lean](Prefix.lean) 中 `Window.window_iff` 证明两段对齐历史的等价性，当且仅当所有真值窗口位置的值相同。真值窗口包括在它之前最多只有 `k` 个非空写入的所有位置，含其中的空位。窗口只用真值定义。
3. [Scan.lean](Scan.lean) 的扫描在低分位问真值，在高分位沿用草案。收集到 `k+1` 个非空写入或扫描完毕时停止。未访问尾段保留草案。`Window.error_iff` 证明扫描失败当且仅当真值窗口里存在一个高分错误。此定理不要求高分必然正确。旧尾段仍可能与真值不同。
4. [Positions.lean](Positions.lean) 的 `threshold_iff` 等价地表述为窗口内每个错误的分数均不超过阈值。等于阈值也问。`valid_iff` 和 `decoder_extension` 证明只允许删除界内的有效位置可得到相同结论。
5. [Needed.lean](Needed.lean)、[Policy.lean](Policy.lean) 和 [Optimal.lean](Optimal.lean) 给出精确的逐实例询问下界与上界。高分位固定为草案，低分位可独立变化且每位至少有两种备选值。`Window.product_optimal` 证明同一棵确定性决策树对每个合法真值都正确，且恰好询问真值窗口中的低分位置。`Window.must_ask` 证明任何正确树都不能遗漏这些位置。每次回答只允许返回一个位置的实际值，允许重复询问和依赖先前回答。

最后一项的原因是，若某个低分窗口位置未问，仅改变这一位置就会得到另一条合法历史，整条执行路径和输出均相同，而删除响应可区分两者。上界的决策树只由草案、已知低分掩码及预算构造，树的定义没有读取隐藏真值。证明允许任意输出编码和统一解码器。跨位置相关约束、一次可回答多个位置或可容许错误的策略需要另行分析。这里没有统计置信、分位数或真实数据上的泛化保证。

## 清洁复验

本目录只依赖 Lean 4.36.0 的 Std。在本目录执行以下命令，可按安装位置替换二进制目录。

```powershell
$bin = 'C:/local/lean-env/lean-4.36.0-windows/bin'
python verify_window.py --lean-bin $bin --log replay-window.txt
```

[复验脚本](verify_window.py) 在全新临时目录中重编全部模块，逐一运行 `leanchecker --verbose 模块名` 并核验公理白名单。源码哈希及内核记录见 [replay-window.txt](replay-window.txt)。
