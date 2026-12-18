# CrossWOZ 每个 Request 标签的判断可靠度

该模块估计冻结 SVM 在每个用户轮对单个标签判断正确的概率。每行有 55 个分数，含预测为阴性的位置。值越低，越值得核对。对照排序为对应 SVM 分数的绝对值。概率校准、会话级覆盖、澄清后准确率和阈值效果需要下游独立评估。

## 数据隔离与训练

本分支只打开官方训练集归档。留出集输入仅限 [已冻结的无标签 SVM 输出](../../experiments/requests/meta.json)，逐轮读取 dialogue_id、turn、logits 并核对 slots。未读取留出集原始档案。未利用其他模型的结果或完整集合置信度。输出和训练缓存均不写原文。

1. [oof.py](oof.py) 导入已冻结的 [train.py](../train.py) 和 [data.py](../data.py)。按对话编号做四折 GroupKFold，每折仅在训练部分拟合词表、IDF 和 55 个 LinearSVC。折外行数为 10,587、10,587、10,586、10,586。训练集有 42,346 个用户轮，其中 39,753 轮的整个预测集合正确，与原记录一致。
2. [fit.py](fit.py) 的训练目标为逐项错误指示量。共 \(42,346\times55=2,329,030\) 个判断，其中 2,881 项错误。保留所有真实阳性、预测阳性、排名前二或间隔至少为 −0.80 的项。余下项独立以 1/20 概率抽入并赋权 20。种子为 97231。抽样后共 200,722 项，包含全部 39,413 项真实阳性和全部错误。权重之和为 2,345,556，随机抽样使其与总体项数有差别。
3. 共 36 列特征，包括本项原始间隔和绝对值、排名、同组竞争项、整轮分数分布、标签编号、标签组、轮次和同一对话更早的无标签 SVM 分数。历史仅由先前用户轮的模型输出来计算。没有原始文本特征。逐槽模型由所有标签共享，类别列使用 HistGradientBoostingClassifier 的原生类别划分。
4. 固定 135 轮提升，学习率 0.065，最多 10 叶，最小叶 55 项，L2 系数 12，禁用提前停止。取模型输出的无错误概率，保留 12 位小数。全部校验与参数见[锁定记录](protocol.json)，锁定时已完成训练折外分数计算，尚未运行可靠度模型。留出分数来自在完整训练集拟合的 SVM，历史行只引用同一对话前文。

## 输出

[验证集](../../experiments/slots/val.jsonl)和[测试集](../../experiments/slots/test.jsonl)分别为 4,229 与 4,238 行，合计 465,685 个置信分数。每行严格包含字符串 dialogue_id、整数 turn 和长度 55 的浮点数组 confidence。索引顺序采用 [meta.json](../../experiments/slots/meta.json) 的 classes，与原始 SVM 完全一致。以键连接 [SVM 验证集](../../experiments/requests/val.jsonl) 和 [SVM 测试集](../../experiments/requests/test.jsonl)。分数 \(q_j\) 的含义为对当前二元判断正确性的估计，不能直接当作标签出现概率。保留原模型标签集合，任何澄清策略由下游另行决定。

## 回放与限制

从工作区根目录运行以下命令。前两条为结构和合成因果顺序检查。第三条以冻结训练折外分数重新训练可靠度模型并比对已有文件，第四条仅在内存中独立复算原始 SVM 以检查数值波动。

    python -B -m publiceval.slots.audit
    python -B -m publiceval.slots.test_features
    python -B -m publiceval.slots.fit
    python -B -m publiceval.slots.compare_oof

本机 Python 3.12.7、scikit-learn 1.5.1、NumPy 1.26.4、SciPy 1.17.1。使用 CPU。从 [train_oof.npz](../../experiments/slots/train_oof.npz) 重训逐槽模型两次，两个输出文件及元数据逐字节一致。[audit.py](audit.py) 只用标准库，核对 SHA256、列顺序、键、长度、取值范围和抽样计数。[test_features.py](test_features.py) 验证抽样前后特征一致以及其他会话或后续轮次不影响当前特征。

原始 SVM 使用三线程并行拟合。按相同随机种子全部重建时观察到微小浮点差异，原始折外文件无法保证逐字节再现。一次 [compare_oof.py](compare_oof.py) 重算的最大绝对差为 \(4.279\times10^{-5}\)，平均绝对差为 \(3.354\times10^{-6}\)，二元判断变化 0 项。原始训练路径为 **python -B -m publiceval.slots.oof --outdir experiments/slots/alternate**。该命令可单独检查折外结果，重建的新文件不替换冻结缓存。精确回放使用已保存的原始缓存，训练和审计脚本会拒绝校验和不同的文件。
