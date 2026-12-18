# 公开检索排序复核方案

主对话在 2026 年 12 月 16 日确定此方案。已知道 Kim-el BM25 的 nDCG@10、已查看两个公开 E5 排序文件的前 240 字节和文件清单。尚未计算 E5 成绩和排序差。它是内部事先固定的复核方案，没有外部登记。

1. 在 [BEIR FEVER 的 test](https://huggingface.co/datasets/BeIR/fever-qrels) 全部 6,666 题上，对齐 [FEVER 原始证据](https://fever.ai/dataset/fever.html)的页面组。采用 [Kim-el BM25](https://huggingface.co/datasets/Kim-el/fever-ner) 与 [MTEB 两套 E5 排序](https://huggingface.co/datasets/mteb/mteb-lite-run-files-e5)。不运行原模型，不下载模型权重，不把仅命中某页写成对应证据句已被提取。
2. 按已发布的顺序截断。主截断 10，另列 1、3、5、20、50、100。主对照为 E5-Mistral-7B-Instruct 和 Multilingual-E5-Large。两者分别与 BM25 的对照也报告。缺失题不静默删除。若文件格式确实无法对齐，停止该对照。
3. 每个排名计算逐页 nDCG、逐页召回均值、命中至少一页、命中全部标注页、命中任一完整证据组对应的所有页面。每对计算完整组通过题数之差。当仅保留二值页面相关性、另留最短组长度、另留全部组大小及每页进入组的次数时，分别计算相容重组下的差值紧界。任一题的两套系统必须使用同一组关系。
4. 区分真实两套排序在两种指标下顺序相反、只凭相关性无法判断胜者、实际胜者不变。零交叉是可接受结果。按固定的整组标签作描述性比较，不推断每种重组在语义上都成立，不做总体显著性声明。不得把 BEIR 的相关性评估说成原本旨在测量完整证据。
