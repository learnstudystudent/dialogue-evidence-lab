# 应用审稿意见｜检索命中后，是否优先取后两段？

**建议保留为有条件的检索基线。** 可报告的贡献是固定检索排名与输出预算，量化窗口方向对完整引用覆盖的影响及代价。现有证据不足以主张方向规则首创、跨任务通用或答案更准确。

据[原报告第 4、5 节的存档摘要](../reference/README.md)，MultiDoc2Dial 先在 validation 探索，再用共享文档库的 train 复查。19,332 轮中，十段预算下，中心加后两段 F 比前后各一段 W 多找齐 802 轮，差 **+4.15 个百分点**，对话簇配对 95% 区间 [3.67, 4.64]。另将 F 逐轮裁到不超过 W 的正文词数，净增 609 轮，分解为多段 +644、单段 −35。后者是单边限额，两组实际词数仍有差异。引用数只能事后分层。

## 三种顺序信号要分开

| 语料 | 原始证据 | 对本地协议的含义 |
|---|---|---|
| MultiDoc2Dial | [Doc2Dial §2、图 3](https://aclanthology.org/2020.emnlp-main.652.pdf#page=3) 用条件与解决方案之间的关系和历史约束选段，文首引用较密。[MultiDoc2Dial §2.1](https://aclanthology.org/2021.emnlp-main.498.pdf#page=3) 切分旧对话、跨文档重组并改写部分话轮。 | [官方字段](https://doc2dial.github.io/multidoc2dial/data_readme.html) 区分文内偏移和话轮序号。文首集中、同轮多段连续都不能单独解释检索中心为何偏在目标之前。打乱邻接同时破坏连续性和方向。 |
| QuAC | [Choi 等，图 5、§5.1](https://aclanthology.org/D18-1241.pdf#page=6) 把节等分为 12 块，发现早轮答案偏前、晚轮偏后，相继答案常在同块或邻块，并设上轮答案位置转移基线。[Chiang 等，图 1、表 2](https://arxiv.org/pdf/1909.10743#page=2) 进一步检验了答案间距对模型的影响。 | [原任务](https://quac.ai/) 给定章节。[本地协议](../quac/PROTOCOL.md) 在开发集全库搜句，历史含原回答摘录，可能凭词面重合重新定位上轮。上轮真答案的位置与本轮 BM25 中心是两种参照，原文没有据此证明 F 胜 W。 |
| QASPER | [Dasigi 等，§2.2、§4.1](https://aclanthology.org/2021.naacl-main.365.pdf#page=3) 要求先满足回答充分性，再优先选文中较早的证据，允许不连续段。官方 Evidence-F1 对多份参考取最高集合 F1。 | [本地协议](../qasper/PROTOCOL.md) 在已知论文内检索，严格子集按任一整组找齐计分，BM25 同分也优先早段。标注偏好与同分规则可能叠加，无法预判 F−W 的符号。该任务能检查非对话迁移，不能验证对话推进机制。 |

三者分别按标注片段、句子、正文段落计费，十个名额的文本量和命中标准不同。应逐库报告，不合并为一个总提升。

## 最接近的扩展先例

- **同一数据集。** [Jiang 等，DialDoc 2022 附录 A](https://aclanthology.org/2022.dialdoc-1.12.pdf#page=7) 在建索引时将不足 60 token 的短段优先与后一段合并，节末才并向前段。其方案同时去重和重切，不能把系统收益单独归于方向。
- **检索后扩展。** [RETRO §2.3、附录 E](https://proceedings.mlr.press/v162/borgeaud22a/borgeaud22a.pdf#page=3) 在语言建模中取命中块及其原文后继块。按 [LlamaIndex 官方文档](https://developers.llamaindex.ai/python/framework/module_guides/querying/node_postprocessors/node_postprocessors/)和[源码](https://raw.githubusercontent.com/run-llama/llama_index/main/llama-index-core/llama_index/core/postprocessor/node.py)，`PrevNextNodePostprocessor` 可用 `mode="next", num_nodes=2` 表达 F 的局部邻域，也支持只取前文或同时取两侧。这些先例未提供本地逐中心去重、十项即停的同条件效果比较。

## 最值得补的强对照，按优先级排列

1. **单独检验第三个位置。** 先加对称变体 W′ = (0,+1,−1)，与 F = (0,+1,+2) 共用前两项。再固定相同前三中心和第四个补位中心，在两种窗口均完整、无重叠且补位独立的轮次，九项加同一补位，唯一变化是每组第三项取 −1 或 +2。另报入组率与全样本差。这样能排除边界、去重和十项截断改变中心数的影响。
2. **隔离历史摘录的作用。** 两个对话库除当前问句和衰减历史外，增加仅用上轮回复检索、只保留历次问句两组，各自固定排名比较 F、W、L（只取前两段及中心）和原排名。若仅用上轮回复就能重现差值，还需看绝对覆盖率，并检查检索中心是否落在上轮原文附近，区分位置延续和话题延续。人工坐标、引用和真实文档归属只用于事后分析。
3. **挑战固定方向。** 在相同中心与 ±2 候选内，用查询相关性选两邻作自适应对照，另设同节优先。给各法同一预设词数上限和扫描规则，披露实际消耗、各自独赢及按对话或论文配对的区间。QASPER 另以固定随机种子打破同分，单列非零分和零分同分的影响。若换同分规则或增强中心检索后方向反转，结论限于原设置。

**审查范围**　只读[历史协议](../reference/PROTOCOL.md)、[窗口协议](../reference/WINDOW_PROTOCOL.md)、[复查协议](../reference/RECHECK.md)、上述报告和两份外部语料协议。未运行实验，未据协议推断 QuAC 或 QASPER 的实测结果。已核对 [QuAC 官网](https://quac.ai/)与[更新说明第 3 页](https://quac.ai/updated_datasheet.pdf#page=3)的许可标示分别为 CC BY-SA 4.0 和 CC BY 4.0，保留差异。[AllenAI 数据卡](https://huggingface.co/datasets/allenai/qasper)与[加载脚本](https://huggingface.co/datasets/allenai/qasper/blob/main/qasper.py)可核对任务和 v0.3 文件名。
