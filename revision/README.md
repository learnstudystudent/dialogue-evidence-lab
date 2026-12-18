# 用户改口后，对话系统最少要记住什么？

**先读[研究方向审核](reports/DIRECTION_AUDIT.md)。** 当前主问题是用户改口后哪些要求必须保存、哪些分歧值得追问。可直接打开[逐例审核页](phase3/audit.html)或查看[复算指南](phase3/README.md)。[交互演示](phase3/demo.html)展示有条件的结构化核对。真实模型的[逐例结果](reports/phase3/mandarin_cases.jsonl)来自合成题。通用识别和工业收益未通过验收，黑箱批次与普通槽位分类的扩展已冻结。

**第二轮已完成。** 先读[第二轮验收报告](reports/PHASE2.md)和[运行指南](phase2/README.md)。本轮新增多父线性模型的实数 Lean 证明、跨学科对照、可运行模块、96 个合成问题的真实模型预测和失败分析。快速查看单个实例可运行 `python -B -X utf8 -m phase2.demo M001`。下文保留第一轮森林模型的背景及运行步骤。

**本地研究原型 · 2026 年 12 月 16 日**　适用场景为明确的固定值、相对差值和用户直接指定新值。核心研究对象是已经解析出的字段及依赖。没有调用在线模型、发送日程、改动实际业务或发布研究成果。

[主验收报告](reports/ACCEPTANCE.md) · [森林模型证明](theory/proof.md) · [连续修改与追问](theory/sequence.md) · [多父依赖及反例](review/DAG_EXTENSION.md) · [查重记录](review/PRIOR_ART.md) · [Lean 源码](formal/Revision.lean) · [验证原始输出](reports/acceptance.txt)

## 直接体验

在本目录用 Python 3.10 以上版本运行。核心模块仅用标准库。

    python dialogue.py

初始会议 15:00，预备会始终比会议早 30 分钟，提醒始终比预备会早 30 分钟。将会议改到 17:00 后，提醒变为 16:00。再明确指定预备会 14:30 后，完整结构得到提醒 14:00。丢弃了依赖顺序的版本会列出 14:00 和 16:00 两个可能时刻，要求澄清。

也可以在 PowerShell 输入自定义例子，追加 --compact 只保留足够处理单项修改的结构。支持多次 --target 和 --edit。

    python dialogue.py --setup "会议定在15:00，提醒始终比会议早60分钟" --target 提醒 --edit "会议改到17:00"
    python dialogue.py --setup "会议定在15:00，提醒固定在14:00" --target 提醒 --edit "会议改到17:00"

两个例子的初值相同，分别输出 16:00 和 14:00。中文接口只演示明确句式。固定输入用“定在、固定在”，持续依赖用“始终比…早/晚…分钟”，编辑用“改到、保持在、固定在”。以逗号或分号分隔，时间用 24 小时制。直接指定会一直生效，后续指定可覆盖。只处理同一日期的绝对输入，跨日计算显示偏移，不解析时区、自然语言省略、撤销或重建依赖。请勿直接接入实际执行接口。

## 接入已经结构化的对话系统

```python
from engine import compile_plan, clarify
from theory.wire import pack, unpack

values = {"会议": 900, "预备会": 870, "提醒": 840}
parent = {"提醒": "预备会", "预备会": "会议"}
plan = compile_plan(values, parent, ["提醒"], k=1)
payload = pack(plan, values)
restored = unpack(payload, values, ["提醒"], k=1)
assert restored.apply({"会议": 1020}) == {"提醒": 960}
choices = clarify(restored, {"会议": 1020, "预备会": 870})
assert choices.count == 2
print(choices.questions[0].options)
```

生产接口若已有明确父依赖且需要支持多轮修改，应优先保留顺序。用 k 等于字段总数编译即可覆盖任意一次改写宽度。只有确定需要更小的结构载荷并能接受必要澄清时，才使用单改写版本。结构码的接收方必须共享初值、字段名、目标、预算及代码版本，且另行保证完整性。[模块文档](engine/README.md)说明 JSON、错误输入与澄清接口。[编码说明](theory/proof.md)给出结构位数和编解码步骤。

## 验收与复现

    python -B verify.py

该命令离线检查单元测试、计数与编解码、森林穷举、澄清、三轮改写和线性图，逐项失败即停止。三个核心枚举与归档 JSON 必须一致。若系统安装 Lean 4.36.0，且 lean、leanchecker 都能在 PATH 找到，可追加 --lean。也可用 --lean-bin 指向工具链的 bin 目录。Lean 文件仅用核心库。正式验收运行了全部可选步骤。

    python -B verify.py --lean --corpus --download --log rerun.txt

只有 --corpus 会运行英文时间表达实验，该实验使用 scikit-learn 1.5.1。增加 --download 时允许从 Microsoft 公开仓库下载本机缺少的两个 SMCalFlow 2.0 文件。数据、选择规则、许可及限制见[数据说明](data/README.md)。研究包不含数据集、模型权重、Lean 二进制文件或编译缓存。

## 怎样解读这些结果

核心贡献候选是给定输出子集时的精确计数、可以恢复并执行的结构编码、无法唯一回答时的联合候选集和多父线性模型的边界。已知依赖关系、初值共享、指定字段优先是必要假设。不能据此宣称通用大模型已经更可靠、完整对话的 Token 开销下降，或首创性已经获得同行承认。
