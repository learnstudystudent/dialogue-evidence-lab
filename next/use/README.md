# 在本机输入一段对话

有两种入口。只知道两列端点分数时，直接运行根目录的 [select_evidence.py](../select_evidence.py)。有一组已分段的英语文档和一段可见对话时，运行本目录的 [search.py](search.py)。两者都返回一组证据，完全在本机计算，不调用生成模型。示例是自行编写的图书馆问答。

## 只给起点和终点

~~~powershell
python -B -X utf8 next/select_evidence.py
python -B -X utf8 next/select_evidence.py next/example.json --max-nodes 50
~~~

[可编辑的输入](../example.json)使用从 1 开始的位置，左右端点都包含在组内。文档里按自然顺序的每个位置对应一个非负整数起点质量、终点质量和成本。max_items 与 max_cost 分别是段数及总成本上限。break_after 是断开的左侧位置列表，如 [3] 禁止把第 3 段和第 4 段连在同一证据块里。compare_selection 可以给出另一份可行选择。默认拒绝不相容端点。显式添加 --repair 时先做[最大量配对](../direct/README.md)，没有可用质量则拒绝返回误导性的零风险结论。

示例推荐第 2 段。最差情况下，比知道真实配对的同预算对手少得 1/7。若选择第 1 段，最坏会少得 2/7。输出中 worst_case 给出一张真实可行的联合表，能直接检查两列边际和差值。minimax_proved 为真时，返回值是这个模型下的全局最优。达到搜索上限时读取 minimax_range，区间未闭合则只能说已找到一份可行选择。

## 直接输入英语对话

~~~powershell
python -B -X utf8 next/use/search.py --model fusion
python -B -X utf8 next/use/search.py next/use/example.json --model fusion --rule robust --witness
python -B -X utf8 next/use/search.py --model lexical --rule item
~~~

本机已准备研究用本地数值树和 E5。把 [例子](example.json) 中的 documents 替换为自己的英文文档，标题和正文分开提供。id 必须唯一，spans 按文档内实际顺序排列。当前研究版的排名特征使用全库前 20，故文本接口需要至少 20 个片段。小规模纯分数输入没有这个限制。history 按时间排列，含 role 为 user 或 agent 的发言，最后一条为当前 user。只供已可见的内容，避免传入未来回复。选择 corpus 为 multidoc2dial 且不提供 documents 会使用本机完整公开索引。

- 默认 joint 选完整组分数最高的组合。item 用单独训练的逐段模型。maximin 提高最低得分。robust 降低与最好替代者的最大差距，默认最多 500 个分支节点。
- max_words 参数计正文中的英文单词和数字串，不是模型分词器的 token 预算。标题参与检索，未计费。未指定时以本轮固定 F 的十段正文词数为上限。建议在实际调用中直接给出业务段数和词数上限。
- 返回 selected 中的文档和段位置按原顺序排列。加 --witness 可查看当前选择在什么起止配对下相对最优对手差距最大。区间三元组依次为一基起点、终点、整数质量。ordered_pool 是去重候选与原文的映射。
- 建议在长驻进程内复用 Retriever 实例，避免每次加载编码器及 JIT 编译。不同对话以独立 history 输入，不共享历史。运行时不会上传文本，也不自动发送回答给其他人。

## 这个数字能保证什么

[语义联合模型的证书测试](certificate.json)中，3,766 轮原始 D 找齐 2,013 轮。换成精确最小最大后悔后，531 轮降低了最坏损失，实际多赢 6 轮、少赢 8 轮，净减 2 轮。原 D 最坏后悔恰为零的 1,541 轮只找齐 986 轮。证书只回答候选池内、长度至多三段、单一未知块、相同端点质量这一组前提下，改换配对是否可能让另一份选择更优。与真实答案的正确性需要分别评估。不要用这个数值决定是否可以跳过人工复核。

未评估中文、跨语言问答或线上收益。输入的英语例子只演示接口，不能当作效果测试。缓存不随研究压缩包分发。

## 从干净目录准备

按 [总复算说明](../REPRODUCE.md)完成词面模型、公开 E5 与增强模型的训练数组和打分。下面的命令把 80 棵树分别导出成数值数组，不用 pickle。对比四份验证折的全部 3,890,661 个整数分数，包括两模型的组分和逐项分。若只需要词面版，前两条改用 --model lexical。

~~~powershell
python -B -X utf8 next/use/trees.py
python -B -X utf8 next/use/test_search.py
python -B -X utf8 next/use/certify.py
~~~

测试包含零预算、无附加词限、紧预算和宽松预算。验证见证表的两端、断点、费用、实际分差以及候选位置。完整联合模型的额外核对使用互斥搜索求全局值，另与 500 节点限额的实现对照，本次全部闭合。其他输入仍需检查证明标志。
