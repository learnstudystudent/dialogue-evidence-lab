# 校准、语义等价与人工复核的先行工作

检索日期为 2026-12-16。以下页码均从所链接 PDF 首页起算。2026 年仅列 arXiv 链接的工作按预印本处理。本文记录定向检索结果，不构成首创或专利判断。

## 已有的统计框架

| 论文与位置 | 已覆盖的部分 | 本题还需单独证明的部分 |
|---|---|---|
| [Angelopoulos 等，Conformal Risk Control，ICLR 2024](https://proceedings.iclr.cc/paper_files/paper/2024/file/f3549ef9b5ff520a7e41ff3cc306ab2b-Paper-Conference.pdf)，第 3–4 页定理 1、推论 1 | 可交换、有界、单调且右连续的损失适用期望风险控制。对非单调损失可取此后所有阈值的上确界 | 令损失为 \(1[R>q]\) 即可套用，也可直接按秩证明。任意部分纠错涵盖非阈值子集，严格差距见[两站反例](README.md) |
| [Mohri 与 Hashimoto，Language Models with Conformal Factuality Guarantees](https://arxiv.org/pdf/2402.10978)，第 5–6 页式 (4)、定理 4.1 | 对语言输出寻找从此往后均满足事实蕴含的安全退让阈值，再做整份输出的分位数校准 | 权衡轴是既定退让函数的阈值。本题把同一阈值下所有纠错子集和所有合法未来纳入损失。重新定义损失后，统计层依旧标准 |
| [Jeary 等，Verifiably Robust Conformal Prediction，NeurIPS 2024](https://papers.neurips.cc/paper_files/paper/2024/file/0814a342597d65e0832fc7ec9b42c317-Paper-Conference.pdf)，第 5 页式 (7)–(8)、定理 2 | VRCP-C 先上界每个校准样本扰动球内的最坏分数，再取分位数。先对干预取最坏情形已有明确先例 | 该文保护输入扰动后的标签覆盖。本题在离散纠错及共同更新上求行为差异，并在特定结构中精确求最大值 |
| [Yeh 等，End-to-End Conformal Calibration for Optimization Under Uncertainty，TMLR 2025](https://arxiv.org/pdf/2409.20534)，第 1–2 页、第 6 页引理 3.2 | 训练上游模型时纳入下游优化损失，并为不确定集合给出覆盖保证 | 本题直接校准输出行为是否对全部允许选择一致，不要求真实参数本身落入保留的草案集合 |
| [Zhang、Li、Bastani，Conformal Structured Prediction，ICLR 2025](https://arxiv.org/pdf/2410.06296)，第 3 页、第 5 页定理 3.1、3.2 | 结构化预测集合可用带空洞的局部程序表示，论文区分边际覆盖和 PAC 覆盖 | 真程序被结构化集合包含比本题所需条件强。高分错误可使真程序被排除，但在允许未来下不影响目标 |

## 人机对话及最接近的语义判据

| 论文与位置 | 对照 |
|---|---|
| [Ren 等，Robots That Ask For Help，CoRL 2023](https://proceedings.mlr.press/v229/ren23a/ren23a.pdf)，第 5 页式 (4)、命题 2 | KnowNo 以完整序列为校准单位，按各步真动作最低分构造序列集合，非单例求助。整段校准与主动求助有明确先例。其目标为沿真动作前缀的任务完成，未在该命题中给出保留无害错误及全部未来更新的确定性识别 |
| [den Hengst 等，CICC，NAACL Findings 2024](https://aclanthology.org/2024.findings-naacl.156.pdf)，第 4 页算法 1 | 依据意图集合大小回答、澄清或报告过度模糊。其选择单位是单次意图候选项，未给出多字段修改后的必要询问集合 |
| [Rombach 与 Mehdiyev，Beyond Accuracy，IJDAR 2026](https://www.dfki.de/fileadmin/user_upload/import/17320_s10032-026-00572-y.pdf)，第 3 页 | 文档抽取使用实体级预测集合及单例自动处理。实体边际覆盖不能直接替代整份业务输出的联合保证 |
| [Wang 等，SCP-NL2TL，2026](https://arxiv.org/pdf/2608.05439)，第 5 页式 (10)–(11)、定理 1 | 自然语言转时序逻辑，以语义等价辅助打分，校准接受且翻译错误的联合风险。整条公式的接受或拒答与本题逐字段纠正后始终给出经核对的目标有别。该文的联合风险也不等于接受条件下的错误率 |
| [Opoku 与 Banahene，ToolChain-CRC，2026](https://arxiv.org/pdf/2606.18467)，第 8 页定理 1 | 将自适应工具调用纳入整轨迹损失，在轨迹可交换、阈值策略单调等前提下控制期望风险。单条已发生轨迹的风险与同一输入上同时量化所有合法未来有所区别 |

## 部分纠错和最少核验

- [Verghese 等，Harmful Partial Interventions and Benign Leakage in Concept-based Models，2026](https://arxiv.org/pdf/2610.21750) 第 5 页定理 1 给出纠正概念而保持残差固定时平方损失可大幅增加的构造，随后讨论部分纠正。不能把“局部纠正可能有害”作为本题首创。这里的两站例子专门区分所有阈值与所有子集，进一步给出覆盖全部纠错的精确组合分数。
- [Yu 等，Conformal Prediction under Partial Verification，2026](https://arxiv.org/pdf/2610.10829) 第 3–4 页定理 1、2 区分准确停止与最少前缀证书。其目标是在校准候选池中少核验而维持完整校准的分位数。本题假设校准标注完整，部署后对单段对话确定可见时间结果。两类“最少询问”的量词和目标不同。

**审慎定位。** 标准共形秩、单调包络、最坏扰动校准、整段风险、语义等价筛选、选择性求助和部分纠正有害都已有邻近或直接先例。这轮未在上述文献中定位到相同的“纠错任意子集与共同未来的精确仿射链分数”或“唯一时间戳及至多 \(k\) 次删除下，失败等价与逐实例最少追问”的完整结论。后者本身也可由保留最近 \(k+1\) 次写入和单格不可区分性短推，宜作为可解释特例。实用增益需要与全错误分数、单次整句拒答、只取阈值上包络等基线在真实对话上评估。

检索词组包括 conformal risk non-monotone envelope、conformal factuality safe threshold、verifiably robust conformal worst-case score、structured prediction partial programs、semantic verification conformal temporal logic、conformal intent clarification user help、entity-level human review、trajectory conformal tool use、harmful partial interventions concept correction、conformal partial verification minimum certificate。主要核对论文的定理、公式或算法，不把关键词命中作为等价证明。
