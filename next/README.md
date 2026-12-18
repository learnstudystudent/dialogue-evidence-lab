# 未配对端点下的对话证据选择

**2026 年 12 月 16 日 · 本地研究包 · 未经同行评议**

[离线交互入口](index.html)　[中文研究稿](output/pdf/evidence-under-budget.pdf)　[三段边界证明](mixed/BOUNDARY.md)　[整段修复器](passage/PRESERVE.md)　[从头复算](REPRODUCE.md)

在有限的上下文里，系统既要找对文段，又要把支持一个判断的证据找齐。本项目研究两个可分开使用的问题。第一，如果只知道证据块的两个端点各在哪些位置上可能性较大，能否确定选哪一组后悔最小。第二，若取证规则要求原段完整，如何在保持既有完整命中的前提下重新使用零散句子的开销。

## 先看哪一个结果

**做理论研究，先看三段这条边界。** 假设每次只有一个未知连续证据块，只固定两列端点质量。系统先公布对各可行选择的概率，对手看到概率但看不到本次抽样。若最大长度不超过三段，对每个固定对手，都能构造一张配对表，让它相对于所有可能抽到的选择同时达到最坏分差。因此可以先求每对选择的最坏分差，再求随机最优。对任意宽度上限大于等于四，六个等成本位置就能使这种计算选错最优策略，所有平局规则都无法补救。

| 长度上限 | 同表约束下的最优损失 | 按逐对上界优化后，在同表约束下的损失 |
|---|---:|---:|
| 4 | 5/6 | 6/7 |
| 5 | 2/3 | 3/4 |
| 6 及以上 | 4/5 | 5/6 |

每行总质量为 6，表内单位为质量，再除以 6 才是归一化损失。三行分别为不同的反例。[六位置 Lean 证明](six_lean/README.md)用实数运输对偶直接验证损失界和两目标的权衡。[独立审计](boundary_audit/README.md)还验证了每个例子里两种最优分布各自唯一。这里反驳的是一种直觉上合理的推广，未推翻任何已发表定理，也未确认世界首创。

**做检索系统，先看实际覆盖。** 在 [MultiDoc2Dial](https://aclanthology.org/2021.emnlp-main.498/) 3,766 个合格验证轮上，移除目标领域的全部训练对话与文档，增强模型比词面模型多找齐 201 轮。配对独赢 354、独输 153，净增 5.34 个百分点，按 661 段对话聚类重抽的 95% 区间为 [4.22, 6.48]。两者每轮都受十段及同一正文词数上限约束。该实验需要已知目标域来选用三域模型。在不需路由的四域合训中，增强版找齐 2,013 轮，原词面版 1,817 轮。对照见[严格排域](fusion_inductive/README.md)和[评分与候选消融](fusion/README.md)。

**已能定位自然段，先试严格修复。** 在 [InSCIt](https://aclanthology.org/2023.tacl-1.27/) 首问固定库中，原主检验从 13 到 17 轮，区间跨零，未通过。两个事后分析发现，任务要求取全原段，旧模型却留下大量不完整片段。在 399 轮里，锁定原有完整段，再用余下的句数与词数选整段，固定库 17→30、按轮扩库 35→65，每轮均不超过旧选择的实际开销，不用候选外句子。两组各有一轮输出为空。若原始任务允许只引一句，优先保留原始结果。详见[原主检验](fresh/README.md)、[整段评分对照](passage/README.md)和[保留条件](passage/PRESERVE.md)。

**对回答有什么影响。** [固定阅读器实验](reader/README.md)将同一公开英文抽取模型分别接到词面组检索和语义组检索后。QuAC 的 4,935 轮答案词元 F1 从 35.36 升至 36.24，CoQA 严格的 2,588 轮从 38.33 升至 40.46。对两项主比较调整后的 97.5% 区间分别为 [0.055, 1.714] 和 [0.994, 3.310] 分。语义逐句模型仍分别达到 36.25 和 41.15。强对照不支持联合选择普遍占优。独立重计 55,348 份输出，重放模型穷举约 4.47 亿个合法答案起止组合，见[阅读器审计](reader_audit/README.md)。

**把数学放回同一问答流程。** [最优随机与固定策略比较](reader_risk/README.md)在两个数据集分别有 2,081 轮和 1,704 轮降低理论最坏后悔。答案 F1 差却只有 +0.057 和 +0.167 分，两个调整后的区间都跨零。全体 13,837 个非首轮问题的双边最优界均逐轮核过，固定最优由整值下界或另一种分支算法复核。详见[独立验收](reader_risk_audit/README.md)。降低后悔对模型内的最坏情形有用，不能据此建议在线默认随机出答案。

**在新划分复查整段保护。** 用同一语料官方名为 train 的[另一划分](confirm/README.md)，不进行训练，改用历史 BM25。1,168 轮中严格修复从 42 增到 71，新增 29 轮、丢失 0 轮，平均正文词数由 211.34 降到 182.08。每轮都没有增加原有句数和正文词数，有一轮空输出。直接整段有 69 轮，与修复的差值区间跨零。这是同源不同划分的预先锁定检验，未做第三方预注册。

[扩库事后复查](rolling_confirm/README.md)显示保护对象很重要。沿用原 F 的实际预算，只保护 F 已有完整段并合并新旧候选时可达 126 轮，相对首次修复的 71 轮，新增 72 轮且丢 17 轮。若把首次修复的完整段全部锁定，则升至 80 轮且零丢失，已知答案的上限为 81 轮。只用新池直接选段有 133 轮，但丢掉 F 的 9 个旧命中。

**费用上限或分数特别大。** 设 D 为两列归一化端点质量变化的绝对值之和，K≥1 为最多能取的段数。[稳定性定理](scaling_audit/README.md)给出所有固定策略的统一最坏损失变化上限。最大出处长度为一、二、至少三时，分别为 D/2、KD/2、(K+1)D/2，还可与 1 取小。每一档都有等成本取等例。[加性近似方案](additive/README.md)在宽度固定时把时间对二进制输入位数和精度倒数控制在多项式内。实际代价仍可能很高。一般鞍点分解与稳定性已有先例，相关工作对照见[文献审查](prior_additive/README.md)。

## 三分钟查看与试用

解压后双击 [index.html](index.html) 可离线切换各库、预算和选段规则，拖动六位置反例中的抽样概率，并自行输入三至八段的小问题。页面可修改句子分数、比较完整段保护方式并导出输入。阅读器比较和扩库回放也可直接切换。页面内的数据随包分发。以下 PowerShell 命令从含 next 文件夹的父目录执行。

~~~powershell
python -I -S -B -X utf8 next/verify_all.py
python -I -S -B -X utf8 next/wide/solve.py
python -I -S -B -X utf8 next/passage/preserve.py
python -I -S -B -X utf8 next/band_lp/scale.py
~~~

这四项只使用标准库。第一项核对存档、分数证书、示例和关键数字。第二项求解任意宽度的三个六段反例。第三项对[自编的分段样例](passage/example.json)重新分配句子。第四项对一个合成的 600,032 单位问题先做最小总边际误差投影，再报告原问题的可证损失区间。

装好 [requirements.txt](requirements.txt) 中对应的科学计算依赖后，还可运行以下命令。

~~~powershell
python -B -X utf8 next/select_evidence.py
python -B -X utf8 next/mixed/example.py
python -B -X utf8 next/band_lp/validate.py
python -B -X utf8 next/verify_all.py --tests
~~~

前两项共享 [example.json](example.json)。同一输入下，最优固定选择的归一化最坏损失为 1/7。若对手看不到本次抽样结果，以 1/3 取第一段、2/3 取第二段，最坏期望降至 2/21。若抽样结果会先泄露给对手，随机化的这个优势消失。接口用从 1 开始的编号，支持文档断点和逐项成本。请检查返回的最优性标志。限制搜索轮数时，未闭合的上下界不得作为精确解。

## 使用自己的对话

~~~powershell
python -B -X utf8 next/use/search.py next/use/example.json --model fusion
python -B -X utf8 next/use/search.py next/use/example.json --model fusion --rule robust --witness
~~~

[文本检索器](use/README.md)接受已切段的英语文档和可见对话历史，在本机完成打分与选择。第一条按完整组总分选择，第二条输出固定选择的最坏配对与替代者。由于使用全库前二十的排名特征，文本接口至少需要二十段。文档和当前问题不发送到第三方。当前研究机已经有必要的本地训练产物。**压缩包不含模型权重、语料和私有数值缓存**，全新环境需要依照[复算说明](REPRODUCE.md)重建。离线网页、分数例子与整段修复器无需下载这些文件。

## 结果可以支持哪些判断

* **评分信息起主要作用。** 四域合训只加语义特征、不增加候选，净增 126 轮。只加候选不加特征，净增 28 轮且区间跨零。增强模型逐项训练已覆盖 1,985 轮，联合选择多出的 28 轮区间同样跨零。
* **外部复验有正有负。** 相同的既有语义模型在 QuAC 和 CoQA 严格组分别净增 110/4,935、156/2,588 轮。限制在旧候选范围内仍分别净增 102、144 轮。联合解码在两组反而比逐句模型少 8、7 轮。InSCIt 固定库主比较未过关，313 轮连一份完整参考也不在库中。各任务的输出单位和参考逻辑不同，不相加总。
* **看不到历史回答，效果明显下降。** 统一使用只根据用户问题计算的逐轮预算。有原回复时增强版覆盖 1,987 轮，只删除回复则为 1,496 轮，训练也删除后为 1,605 轮。原始问题序列始终保留，尚未测量用户真实互动。
* **理论损失不等于回答正确率。** 在四域合训模型上，私有随机化相对最优固定选择使 2,215 轮模型后悔变小，平均由 0.31577% 变为 0.23222%。固定方案实际找齐 2,011 轮，随机分布按标注计算的命中期望约 2,009.012 轮。原方案有 1,541 轮后悔恰为零，其中漏项 555 轮。不要仅靠这个证书决定自动放行或跳过人工复核。
* **证据来自多轮公开英文开发集。** 部分划分在此前已经查看过。结果包含事前锁定的新库主检验、同源跨划分复验及分开报告的事后探索。尚无中文、真实生成对话或工业线上收益的验证。材料未投稿，未对外发布。

## 研究地图

| 重点 | 证明、实现和结果 |
|---|---|
| 端点与决策 | [精确分差](robust/README.md) · [确定性最小最大后悔](minimax/README.md) · [双边响应](mixed/README.md) · [六段边界](mixed/BOUNDARY.md) |
| 长证据 | [有理数求解器](wide/README.md) · [流图线性规划与缩放](band_lp/README.md) · [运输对偶核验](boundary_audit/README.md) |
| 大预算算法 | [三档稳定性](scaling_audit/README.md) · [加性近似](additive/README.md) · [运算复查](additive_audit/README.md) · [难例压力试验](additive_stress/README.md) |
| 回答指标 | [固定阅读器](reader/README.md) · [逐窗审计](reader_audit/README.md) · [问答与随机策略](reader_risk/README.md) · [双边复核](reader_risk_audit/README.md) |
| 整段证据 | [保留定理](passage/PRESERVE.md) · [同源新划分](confirm/README.md) · [扩库比较](rolling_confirm/README.md) |
| 补充形式证明 | [旧段不丢](preserve_lean/README.md) · [路径振幅](stability_lean/README.md) · [近似误差](bridge_lean/README.md) |
| 工程对照 | [独立端点预测](direct/README.md) · [通用规划与剪枝](robust_review/README.md) · [合成计时](timing/README.md) · [人工复查排序](triage/README.md) |
| 对话实测 | [学习基线](decision/README.md) · [冻结编码器](dense/README.md) · [重建训练域](fusion_inductive/README.md) · [外部检索](fusion_transfer/README.md) · [外部核验](transfer_audit/README.md) |
| 使用条件 | [移除历史](history_stress/README.md) · [无回答重训](history_train/README.md) · [新库](fresh/README.md) · [完整段修复](passage/PRESERVE.md) |
| 窗口与评测 | [QuAC](quac/README.md) · [CoQA](coqa/README.md) · [QASPER](qasper/README.md) · [最少附加标注](interval/README.md) · [双参考编码](pair/README.md) |
| 学术边界 | [近似与稳定性](prior_additive/README.md) · [有序边际](prior_sharp/README.md) · [标注与编码](prior_math/README.md) · [窗口方向](prior_app/README.md) · [第一阶段存档](reference/README.md) |
| 证明核验 | [三态递推](packing_lean/README.md) · [私有随机化](mixed_lean/README.md) · [五位置失效例](boundary_lean/README.md) · [六位置强反例](six_lean/README.md) |

## 原始文件与验收

[研究稿源文件](paper/evidence-under-budget.tex) 使用 Tectonic 与 Windows 上的微软雅黑、Arial、Consolas 编译。PDF 已嵌入所需字形。离线验收按 [文件指纹](MANIFEST.sha256) 逐一检查源文件与结果，完整命令和所需环境见 [REPRODUCE.md](REPRODUCE.md)。指纹用于检测文件变化，不表示已有独立第三方签名。
