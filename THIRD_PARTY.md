# Sources, scope and third-party notices

[中文说明](#使用范围) · [MIT](LICENSE) · [Reproduction](REPRODUCE.md)

The root MIT license applies to original project material to the extent the contributors can license it, including code, original proofs, reports, examples and interfaces. Upstream data, model artifacts, third-party excerpts and embedded font subsets retain their respective terms. No endorsement by dataset or model authors is implied. The snapshots include aggregate metrics, generated predictions, record identifiers, some derived labels and numerical arrays. The original datasets, pretrained model weights, toolchains and browser runtime are not bundled.

## Data provenance

- [SMCalFlow 2.0](revision/data/README.md) by Microsoft Research Semantic Machines. The project uses a filtered experiment and aggregate results. See the [upstream project](https://microsoft.github.io/task_oriented_dialogue_as_dataflow_synthesis/) and [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
- [CrossWOZ](https://github.com/thu-coai/CrossWOZ/tree/df82c9fdff91b9b130f2d6b89110d3870ba6260e) by the original CrossWOZ authors. [Apache License 2.0 text](revision/data/crosswoz/LICENSE). The [experiment](revision/experiments/crosswoz/README.md) maps public requests to slot labels, saves predictions and compares simulated decisions. All transformations and scores are this project's work. See [pinned sources](revision/publiceval/data.py).
- [MultiWOZ 2.2](https://github.com/budzianowski/multiwoz/tree/fe0c8e65cfcd8462bd33c86e35f21addc84ca82b/data/MultiWOZ_2.2). [Upstream MIT notice](revision/data/multiwoz/LICENSE), copyright 2019 Paweł Budzianowski. See the [task definition](revision/publiceval/REPLICATION.md) and [pinned fetcher](revision/publiceval/multiwoz/fetch.py). The arrays contain derived predictions, scores, fold assignments or identifiers.
- [MultiDoc2Dial](https://aclanthology.org/2021.emnlp-main.498/), [QuAC](https://aclanthology.org/D18-1241/), [CoQA](https://aclanthology.org/Q19-1016/), [InSCIt](https://aclanthology.org/2023.tacl-1.27/) and [QASPER](next/qasper/README.md). Data selection and recovery instructions are in the [evidence guide](next/REPRODUCE.md). Study-specific filters mean scores need not match official benchmark scores.
- [Evidence and ranking sources](frontiers/comparison/README.md), [cross-corpus checks](frontiers/transfer/README.md), [KILT dialogue](frontiers/dialogue_check/README.md), [MT-Bench judgments](frontiers/judging/README.md) and [streaming ASR traces](frontiers/streaming/README.md). Each study lists its public inputs and describes its transformations.

## Models and runtime dependencies

[BGE and Qwen experiments](revision/experiments/README.md), [Mandarin revision experiments](revision/experiments/phase3/README.md), [E5 retrieval](next/dense/README.md) and the [fixed RoBERTa reader](next/reader/README.md) link to their model sources. Each dependency and model is subject to its own license. Use the versions identified in the study guides. Check the corresponding terms before downloading, using or redistributing data and derived materials. Downloaders may contact upstream hosts when explicitly run.

## 使用范围

仓库根目录的 MIT 许可覆盖贡献者有权授权的原创材料。另行取得的语料、模型、第三方摘录和论文内嵌字体仍适用各自的条款。发布内容含实验统计、合成测试题、公开数据的记录编号、部分衍生标签、模型预测与分数数组。文库原文、模型权重、编译环境、访问凭据及本机缓存不在发布范围。复用时请保留相应许可和来源，按实际使用的版本引用原作者。
