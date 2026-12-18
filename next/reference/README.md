# 第一阶段对话窗口实验存档

本目录保留上阶段报告第 4、5 节涉及的预先约定和总体统计，以便离线检查本阶段[应用先例审阅](../prior_app/README.md)引用的数字。

原研究在 [MultiDoc2Dial](https://aclanthology.org/2021.emnlp-main.498/) 的 validation 上探索检索邻域方向，再在共享文档库的 train 上复查。19,332 个合格回复中，只限十段时，向后补两段的 F 找齐 5,111 轮，对称补前后各一段的 W 找齐 4,309 轮，净增 802 轮，对话簇 95% 区间为 3.67 到 4.64 个百分点。若 W 和 F 都不超过未扩展的 B 每轮词数，净增 782 轮。另行保持 W 不动，将 F 的逐轮正文词数裁到不超过 W，净增 609 轮，多引用净增 644 轮，单引用净减 35 轮。

本阶段检索器的词数上限使用 F，自身目的和主比较已经变化。旧结论无法外推到自由回答历史或论文证据。详见 [CoQA](../coqa/README.md) 和 [QASPER](../qasper/README.md)。

以下五份文件由第一阶段纯字节复制，历史文本的相对指令只描述当时的复查流程。当前复现以 [REPRODUCE.md](../REPRODUCE.md) 为准。

* [历史约定](PROTOCOL.md)
* [窗口方向约定](WINDOW_PROTOCOL.md)
* [跨划分复查约定](RECHECK.md)
* [两种窗口都受 B 限制的聚合结果](recheck.json)
* [只裁剪 F 的逐轮限词复核](matched.json)

旧归档 nlp-frontiers-20261216.zip 的 SHA-256 为 2a30e7ebbbb8aa606c82486fb9756988d4faa11552ec855417f7dfe706876293。当前研究包无需同时解压旧归档。
