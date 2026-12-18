# 第二轮复现与运行指南

[研究结论与失败样本](../reports/PHASE2.md) · [Lean 说明](../formal/field/README.md) · [国际文献对照](../review/cross/REVIEW.md) · [完整原始验收日志](../reports/phase2_replay.txt)

## 在本机查看模型改口案例

在项目根目录进入 PowerShell，执行下列命令。案例号可选 M000 到 M047，这是从已归档的真实模型输出做离线回放。

    python -B -X utf8 -m phase2.demo M001

M001 会展示一个容易漏判的情况。模型漏掉桌子的新数量，但车次被用户直接指定，最终输出碰巧正确。M000 可查看错误格式的处理。每条真实预测含模型原文。评分程序的每个失败样本都保留在分母内。

## 接入智能体

用已知的字段初值、直接系数、输出字段和最大同时指定数编译。未指定值按照初值与上游变化量重算，直接指定时切断输入边。持续更新以已生效字段的并集计算预算。下例不调用任何外部系统。

~~~python
from engine.linear import compile_linear
from engine.intent import propose

plan = compile_linear(
    {"原料":30, "工时":15, "费用":45},
    {"费用":{"原料":1, "工时":1}},
    ["费用"], k=2)
s = plan.state()
p = propose(s, '{"原料":50}')
assert p.status == "preview"
assert p.after.read()["费用"] == 65
assert s.read()["费用"] == 45
s2 = p.after.revise({"费用":45})
assert s2.read()["费用"] == 45
assert s2.revise({},release=["费用"]).read()["费用"] == 65
~~~

- 模型可返回只含显式指定字段的 JSON，例如 {"原料":50}，未知时返回 ?。需要自定义模型接口时，调用 engine.intent.interpret(state, utterance, extract)。extract(context) 由宿主提供，接收字段、当前固定值、输出、用户原话和格式说明，返回上述字符串。由宿主决定是否采纳预览。当前实验中模型提示使用题面提供的额外完整信息，不能把结果当成通用回调的精度。
- 核心计算支持整数与 fractions.Fraction。JSON 意图接口只接受绝对整数，拒绝未知字段、重复键、布尔、格式错误和超预算。解除已有覆盖经单独的 release 参数显式指定。恢复后的输出可能影响多个下游字段。固定无环结构之外的需求变化需要从完整源数据重新编译。
- Plan 中只保存预算允许的指定输出所需的总效应列及共享基线，原图有些边会丢失。LinearPlan.to_json() 与 LinearPlan.from_json() 可以往返。若需要扩大预算或增加输出，请从原图重新编译。不要编辑存档中的预算值。JSON 校验不提供身份或完整性保证。
- 此接口不自动执行业务动作。实际业务仍需自行确定持续依赖、单位、业务合法范围和执行权限。一次提取可能漏掉字段。可利用 Proposal.changes() 查看变动，另核对 after.pins 中变化量为零的显式指定。
- 复杂度取决于总效应的稠密程度、分数位数和预算。编译时可能需要二次空间和三次算术工作量。它适合规模较小、确定可计算的字段关系，不能据此声称节省 Token。

## 重跑验收

完整计分和旧预测哈希复核无需联网、模型权重或 GPU。本机使用 Python 3.12.7。多父模型的核验脚本导入 requests。以下各命令均从项目根目录执行。

    python -B verify_phase2.py
    python -B -m phase2.score
    python -B -m unittest discover -v

若要从空目录重编有理数和一般域证明，Lean 4.36.0 的 lean、leanchecker 在 PATH 时加入 --lean。也可用 --lean-bin 指向工具路径。要显式核验 ℝ，再将含 Mathlib 4.36.0 及其各依赖的 LEAN_PATH 存到一个纯文本文件，用 --mathlib-paths 传入。文件中建议使用绝对路径。本机 Mathlib 提交和搭建说明见[形式化目录](../formal/field/README.md)。

    python -B verify_phase2.py --lean --mathlib-paths mathlib-paths.txt --log rerun.txt

完整流程将 12 个模块逐个复制进临时目录，先从源码构建再用 leanchecker 逐个重放，核对主要定理的公理列表，还会在临时目录重新生成域版本并与存档比对。不开启 Lean 选项的快测不能替代证明重放。第一轮独立验证仍可用项目根目录的 verify.py。

## 复现模型与语料

[模型流程](../experiments/README.md)给出各版本、训练样本、固定提示与哈希。需要重新推理时，使用本机缓存或按说明取得公开权重，单父实验和多父实验分别由不同脚本运行。不要覆盖原始预测。研究压缩包不含模型、语料 ZIP、第三方库或编译缓存。

- [单父题目](holdout_inputs.jsonl)和[答案](holdout_gold.jsonl)由 [build_holdout.py](build_holdout.py) 生成。持续联动保持差值，固定则保留初值，不明确标记问号。
- [多父题目](multi_inputs.jsonl)和[答案](multi_gold.jsonl)由 [build_multi.py](build_multi.py) 生成。独立使用原始方程求解。组内 6 个编号依次代表改一项、再锁一项、再锁两项、改两项、撤销提议、直接指定输出。
- 在生成模型结果之前，分别记录每一批输入及答案的 SHA-256。[score.py](score.py) 复核哈希，按 id 计分，并把同一模型提取结果交给原方程和新执行器比对。
- 改写题目会改变测试条件。后续如要调参，应把本轮题目作为开发集并准备新的留出数据。
