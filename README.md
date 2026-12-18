# Dialogue Evidence Lab · 对话证据研究

[English](README.en.md) · [五份研究稿](#研究稿) · [各版下载](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/tag/v1.0.0) · [复现指南](REPRODUCE.md) · [MIT](LICENSE)

用户改口后，哪些依赖关系还有效？当对话系统只能读几段资料时，怎样判断证据是否齐全？这里收录三个系列的算法、Lean 证明、离线演示、实验记录及失败案例。研究快照形成于 2026 年 12 月 16 日。所有论文均为未经同行评议的工作稿。

## 从一个可复现的例子开始

假设会议从 15:00 改到 17:00。提醒原先在 14:00，既可能固定在 14:00，也可能始终比会议早一小时。两个解释有相同的初值，改口后给出不同的答案。运行下面的演示，查看程序何时需要追问。

~~~bash
git clone https://github.com/learnstudystudent/dialogue-evidence-lab.git
cd dialogue-evidence-lab
python -B -X utf8 revision/dialogue.py
~~~

下载后也可直接打开 [对话修改演示](revision/phase3/demo.html)、[逐例审核](revision/phase3/audit.html)、[四项对照实验](frontiers/index.html)、[三段只能选一段](supplement/endpoint-risk.html) 或 [证据选择实验台](next/index.html)。GitHub 文件页显示 HTML 源码，浏览器交互需要在本地打开文件。

## 结果与适用范围

| 要研究的问题 | 结果 | 读代码与实验 |
|---|---|---|
| 用户更新要求后该记住什么 | 在字段、依赖与覆盖规则已知的模型里，可以精确计算后续答案与最少确认项。自然语言理解仍可能出错。 | [结构引擎](revision/engine/README.md) · [逐例复核](revision/reports/DIRECTION_AUDIT.md) |
| 哪些检索与审核策略有效 | 比较多轮文档检索、证据组标记、答案换序复判和字幕延迟。复判预测未稳定超过同成本随机抽查。 | [四项研究](frontiers/README.md) · [标记工具](frontiers/comparison/SIDECAR.md) |
| 何时能先逐对求最坏分差，再优化随机选段 | 对单个连续证据块，固定端点边际，允许所有合法配对，且对手看不到本轮抽样。普遍保证成立当且仅当最大块长至多三。自四起有六位置反例。 | [定理及反例](next/mixed/BOUNDARY.md) · [Lean 验证](next/six_lean/README.md) · [稳定性](next/scaling_audit/README.md) |
| 已找到的完整原段能否保住 | InSCIt 另一划分上，1,168 轮中完整命中从 42 增至 71，旧命中无一丢失。直接选段命中 69 轮，两者差异未达显著。 | [修复器](next/passage/PRESERVE.md) · [复核](next/confirm/README.md) |

### 对工程采用影响最大的负结果

- [独立端点实验](next/direct/README.md)中，MultiDoc2Dial 的 3,766 轮里，最小最大后悔法找齐 1,779 轮，端点分数相乘找齐 1,809 轮，直接训练证据组模型找齐 1,817 轮。
- [固定英文阅读器](next/reader/README.md)下，语义增强组模型相对词面组模型的 QuAC、CoQA 严格组回答 F1 分别提高 0.881 和 2.138 分。与语义逐句模型相比，未显示显著优势。
- [随机策略实验](next/reader_risk/README.md)刻意抹去了已有分数的配对关系。随机选择降低了模型内最坏后悔，但两组回答 F1 的改善均未通过预定检验。[人工复查排序](next/triage/README.md)也支持优先尝试简单的置信度基线。

这些实验使用各自规定的入组规则。不同子集的结果不可相加。真实用户满意度、生产成本与通用生成式回答质量仍待验证。

## 研究稿

| 主题 | PDF | LaTeX |
|---|---|---|
| 对话中最少需要确认哪些字段 | [12 页](revision/output/pdf/confirmations.pdf) | [源文件](revision/paper/confirmations.tex) |
| 纠正、撤回与校准 | [11 页](revision/output/pdf/calibration.pdf) | [源文件](revision/paper/calibration.tex) |
| 多轮文档对话与检索窗口 | [4 页](frontiers/dialogue-note.pdf) | [源文件](frontiers/paper/dialogue.tex) |
| 证据分组与检索排名 | [6 页](frontiers/evidence-note.pdf) | [源文件](frontiers/paper/evidence.tex) |
| 未配对端点下的对话证据选择 | [34 页](next/output/pdf/evidence-under-budget.pdf) | [源文件](next/paper/evidence-under-budget.tex) |

## 复核和引用

在仓库根目录执行下列命令。使用 Python 3.12，仅需标准库。第一条检查三个研究快照的文件摘要，其他命令分别运行例子。

~~~bash
python -I -S -B -X utf8 verify_release.py
python -I -S -B -X utf8 next/wide/solve.py
python -I -S -B -X utf8 next/passage/preserve.py
~~~

[复现指南](REPRODUCE.md)列出离线测试、模型重放和历史包的区别。[补充材料](supplement/README.md)包含搜索草稿、浏览器测试及验收记录。内部复核、数据划分与外部同行评议应分别判断。研究使用 Codex 辅助编写、运行和交叉检查，仍需独立复现。

原创材料按 [MIT 许可](LICENSE) 发布。第三方资源见 [来源及许可说明](THIRD_PARTY.md)。引用请注明[版本](CITATION.cff)并一并引用用到的原始研究、语料和模型。
