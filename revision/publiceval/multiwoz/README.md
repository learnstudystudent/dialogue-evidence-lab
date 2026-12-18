# MultiWOZ 2.2 英文外部验证的盲态预测

本目录把 CrossWOZ 的字符 SVM 和逐槽可靠度模型迁移到英文。两级模型均只在 MultiWOZ 官方训练集上重新拟合。该分支交付原始分数和二元预测，留出标签、阈值选择、澄清模拟和评分由独立分支处理。

## 数据与观测单位

来源为 [MultiWOZ 官方仓库的 2.2 版说明](https://github.com/budzianowski/multiwoz/blob/fe0c8e65cfcd8462bd33c86e35f21addc84ca82b/data/MultiWOZ_2.2/README.md)。固定提交 fe0c8e65cfcd8462bd33c86e35f21addc84ca82b。采用官方 train、dev、test 原始划分。逐个 USER 轮取全部 frames 的 state.requested_slots 并集，保留带领域前缀的原名和空集。turn 为原始 turns 列表的零基索引，包含中间的 SYSTEM 轮。候选表只从训练集提取，按字符串排序，保留仅出现一次的字段。不借助官方全局 schema 扩充词表。

| 划分 | 原始分片数 | 对话数 | USER 轮数 | 该分支读取请求标签 |
|---|---:|---:|---:|---|
| train | 17 | 8,437 | 56,776 | 是 |
| dev | 2 | 1,000 | 7,374 | 否 |
| test | 2 | 1,000 | 7,372 | 否 |

[fetch.py](fetch.py) 只获取原始分片、仓库许可证和数据说明，保存在 [data/multiwoz](../../data/multiwoz/)。首次取得官方 Git 树后核对每个 blob 的字节大小与 Git SHA-1，再写入含完整 SHA256 的[来源清单](archives.json)。重放优先读取本机文件。没有调用外部模型。

[inputs.py](inputs.py) 对 dev、test 逐行匹配固定格式，只解码 dialogue_id、speaker、turn_id、utterance 四项。嵌套标注字段不参与解析。训练分片同时走该读取器与正常 JSON 解码路径，每个 USER 轮的键与两段输入必须完全一致。文本特征只取当前用户话语和紧邻的上一条系统话语。无上句时使用空串。除轮次编号外，分类器不接收文件编号、对话标识、领域元数据、后续轮次或额外历史。

## 迁移方法

1. [svm.py](svm.py) 复用 [CrossWOZ 的字符向量化](../train.py)。当前用户话语使用一至四元字符组，最小文档频率 3。上一系统话语使用一至三元字符组，最小文档频率 5，缩放 0.42。原向量化过程会删除空白并在字符串两侧添加边界符。没有为英文额外设计分词、词典或提示。
2. 以完整 dialogue_id 为组做四折 GroupKFold。每折只用 42,582 个训练 USER 轮拟合词表、IDF 和分类器，另外 14,194 轮生成折外间隔。每个标签一个 LinearSVC，C 为 4，dual 为真，tol 为 0.0001，最多 4,000 次迭代，种子为 2487 加列号。四个独立 CPU 进程分别拟合标签，进程内数值库设置单线程。为统一训练与部署接口，原始间隔四舍五入到小数点后九位。
3. 46 个训练标签中，attraction-parking、police-department、taxi-name、train-name 分别只出现在一个训练轮。若某折训练端没有正例，无法训练二类 SVM，故采用常数 −1。第二折涉及后三列，第三折涉及第一列。其他折没有常数列。最终 SVM 在完整 train 上重新拟合，46 列均由二类分类器给出。训练集和各留出集的对话标识互斥。
4. [fit.py](fit.py) 复用 [CrossWOZ 可靠度参数](../slots/fit.py)。保留 36 个特征中的 31 项。去除依赖更早用户轮预测的 5 项，保留原始轮次编号、单个标签的间隔与排名、竞争项、整轮分数分布和类别列。标签组改用训练标签中第一个连字符之前的前缀。同一轮其他槽的分数均由同样的两段文本预测。
5. 在 2,611,696 项训练折外判断中保留全部 6,594 项错误、全部 15,864 个金标阳性、全部预测阳性、排名前二或分数至少为 −0.80 的项。其余项用种子 97231 独立以 1/20 概率抽取，抽到的项权重为 20。总计 248,576 条训练记录。HistGradientBoostingClassifier 的学习率 0.065，135 次迭代，最多 10 叶，叶子至少 55 项，L2 参数 12，不提前停止。
6. 可靠度为模型预测的该 SVM 二元判断无错的概率，保留小数点后 12 位。对照排序直接使用原始 SVM 间隔的绝对值。概率校准程度与实际澄清收益均需独立实测。

SVM 和逐槽可靠度分别在对应阶段运行前锁定，见 [svm_protocol.json](svm_protocol.json) 与 [protocol.json](protocol.json)。未查看 dev、test 标注或评分来决定特征、采样率或参数。该实验在英文训练集重新学习，不能解释成中文模型直接零样本迁移。

## 输出与独立验收

结果目录为 [experiments/multiwoz](../../experiments/multiwoz/)。[元数据](../../experiments/multiwoz/meta.json) 的 classes 是两份结果共同的 46 列顺序。每行仅含字符串 dialogue_id、整数 turn、按 classes 顺序选出的 slots、46 个 logits 和 46 个 confidence。logits 是有符号的 SVM 决策间隔。非负即预测有请求，负即预测无请求。confidence 越大表示该二元决定越可能正确，低置信的预测阴性同样可以被选中核对。

| 文件 | SHA256 |
|---|---|
| [dev.jsonl](../../experiments/multiwoz/dev.jsonl) | b36818e513360b83280157169b1038054c9d7f8d87bff06ae7858fb0e7a28d6a |
| [test.jsonl](../../experiments/multiwoz/test.jsonl) | dcdff342037c52afb753c9d25483e6d5e07a8ad2cdde361eb820262b6f793afb |
| [meta.json](../../experiments/multiwoz/meta.json) | 16f43733ec06d63f646f3071efe65c1fbd1c7e75bc370eb2217f26e966598a0a |
| [SVM 缓存](../../experiments/multiwoz/svm.npz) | e67efcbb4f8a2c7a0ed338e347bc467464365a7c31ab9107fe1f4086de003035 |

不将用户原文或标注放进预测目录。SVM 缓存仅有折外间隔、折编号和两份留出集间隔。若留出集出现训练中未见的请求字段，模型没有对应列，无法预测该字段。独立评分时应另外报告词表外实例，不应把它们静默删除或计为可通过现有 46 列全量核对修复。本分支未读取留出标签，无法预告此类字段是否存在。

## 回放

从项目根目录运行，已有文件会核对校验和，若不同则拒绝覆盖。若只需要无标签审计，运行最后一条即可。已有 SVM 缓存时，可从第三条重训可靠度模型。

    python -B -m publiceval.multiwoz.fetch
    python -B -m publiceval.multiwoz.svm
    python -B -m publiceval.multiwoz.fit
    python -B -m publiceval.multiwoz.audit

本机 Python 3.12.7、scikit-learn 1.5.1、NumPy 1.26.4、SciPy 1.17.1。首次用完整训练集和四折重建 SVM 约 151 秒。已从冻结 SVM 缓存独立重训逐槽模型，两份 JSONL 及元数据均逐字节一致。尚未在其他软硬件配置上验证浮点结果的逐字节一致性。[audit.py](audit.py) 校验数据、模型来源及预测哈希，复算训练折划分和常量列，验证两份输出所有 678,316 个判断的键、形状、间隔、符号和分数范围，并用合成样本检查逐行特征的时间隔离。
