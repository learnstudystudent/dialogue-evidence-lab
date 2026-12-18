# 逐槽判断可靠度的两项事后探索对照

两个新对照均在原始比较完成后提出，须与原主比较分开报告。训练只使用官方训练集及原来冻结的按对话分组四折折外间隔，未读取或评分留出集请求标签。两个方法共用原 SVM 标签决定。每个输出分数表示对该项当前二元判断正确性的估计，越低越值得核对。

## 输入与条件

[首版协议](protocol.json) 记录源代码和输入的 SHA256。对 CrossWOZ 使用 [train_oof.npz](../../experiments/slots/train_oof.npz) 与[冻结 SVM 输出](../../experiments/requests/meta.json)。对 MultiWOZ 2.2 使用 [svm.npz](../../experiments/multiwoz/svm.npz) 与[冻结预测](../../experiments/multiwoz/meta.json)。两个训练集分别按原始列顺序恢复金标矩阵，核对 GroupKFold 归属及词表。只从留出预测文件使用键、SVM 间隔和标签决定，不把原可靠度模型的预测作为特征。训练和评分职责分开。

### 按槽、按方向收缩的保序回归

记 SVM 有符号间隔为 \(s\)，训练目标为 \(c=\mathbf 1\{\mathbf 1\{s\ge0\}=y\}\)。在所有折外项上按预测正负分别拟合全槽共享的非递减曲线 \(g_\pm(|s|)\)。对每个槽和符号组合，令 \(k\) 为该组合中判断正确数和错误数的较小值。若 \(k>0\)，同样拟合局部曲线 \(f_{j,\pm}\)。报告分数为

\[
\frac{k}{k+10} f_{j,\pm}(|s|)+\frac{10}{k+10}g_\pm(|s|).
\]

空组或只有一种结果的组直接使用全槽共享曲线。每条曲线都用 IsotonicRegression 拟合，自变量超出训练范围时取端点。由于局部权重与该项的间隔无关，混合后对每个固定槽和符号仍单调。保序曲线可产生很多平分，同分处理应由独立的阈值和追问协议统一规定。

### L2 逻辑回归

复用 [CrossWOZ 的 36 项特征](../slots/README.md) 和 [MultiWOZ 的 31 项特征](../multiwoz/README.md)，包含间隔符号、绝对值、距零最近的间隔、整轮阳性数、标签身份及排名等。按原训练脚本保留全部错误、全部真实和预测阳性、前二名、间隔至少为 −0.80 的项，其余项以 1/20 概率抽取并加权 20。核对抽样索引 SHA256 与原提升树模型完全相同。连续列按权重标准化，类别列独热编码，并加槽名与正负交互类别。未知类别忽略。正则化参数 \(C=1\)，无类别再平衡。

初版 [fit.py](fit.py) 的 L-BFGS 达到 1,000 次迭代上限，程序在 CrossWOZ 训练阶段因收敛警告停止，尚未生成任一留出预测。保留初版协议与代码。[后续协议](retry_protocol.json) 只将求解器调整为 Newton-CG，收敛容差 \(10^{-8}\)、目标函数、特征、抽样及上限均不变。运行入口是 [retry.py](retry.py)。

| 语料 | 保序训练判断数 | 局部曲线数 | 逻辑回归训练行与列 | Newton-CG 迭代数 |
|---|---:|---:|---:|---:|
| CrossWOZ | 2,329,030 | 108 / 110 | 200,722 × 314 | 13 |
| MultiWOZ 2.2 | 2,611,696 | 86 / 92 | 248,576 × 258 | 14 |

## 冻结结果与回放

四份 JSONL 只含 dialogue_id、turn、iso、logistic。两个分数数组分别按[元数据](../../experiments/baselines/meta.json)中对应语料的 classes 排列，保留 12 位小数。元数据中的 iso_group_stats 每项依次为列索引、预测是否阳性、该组训练判断数和其中错误数。

| 语料 | 开发集或验证集 | 测试集 | 每行列数 |
|---|---|---|---:|
| CrossWOZ | [4,229 轮](../../experiments/baselines/crosswoz/val.jsonl) | [4,238 轮](../../experiments/baselines/crosswoz/test.jsonl) | 55 |
| MultiWOZ 2.2 | [7,374 轮](../../experiments/baselines/multiwoz/dev.jsonl) | [7,372 轮](../../experiments/baselines/multiwoz/test.jsonl) | 46 |

在项目根目录使用 CPU 回放，已有输出只比较字节，差异会报错。第二条命令只做不含留出真值的静态核查。

    python -B -m publiceval.baselines.retry
    python -B -m publiceval.baselines.audit

本机已复跑两个方法，四份预测及元数据全部逐字节一致。[审计脚本](audit.py) 验证两版协议、源文件与输出哈希、词表、行键、采样索引、概率范围以及同槽同符号下的保序单调性和相同输入间隔的输出一致性。每个方法共检查 1,144,001 项判断。这些核查证明输出格式与重放一致，准确率、校准和追问效果需单独评估。
