# 出租车来源动作的逐位置可靠度

这是一项事后探索，主动作模型已经冻结。两个可靠度模型只对 [prefix 动作候选](../../experiments/referrals/meta.json) 中原来第一名的判断进行打分。精确正确要求 NONE 与 NONE 一致、LITERAL 与 LITERAL 一致，复制动作还要来源字段名完全一致。训练、预测均覆盖四槽全部用户轮，包括没有提到出租车的轮次。

该分支不重新决定动作，不建立永久依赖标签。没有读取留出集标注、下游评分结果或依据留出集选择参数。模型给出正确概率估计，尚需独立校准与评估才能判断追问量是否减少。

## 锁定顺序与数据

1. 在折外预测开始前保存[方案与基模型代码哈希](plan.json)，指定原始输入、按对话四折、缺类规则、特征范围、模型参数和全量训练策略。
2. 在训练可靠度模型前保存[特征及模型实现哈希](fit_protocol.json)。两版锁定记录使用训练输入和原始 prefix 文件的 SHA256，不依赖任何校准或评分文件。
3. 采用与 [MultiWOZ 2.2 出租车任务](../referrals/README.md) 相同的原始分片。每个用户轮只用当前文本及同一对话先前的语句和模型输出。文本读取器在开发集及测试集只解码 dialogue_id、speaker 和 utterance。输出键的 turn 为从零开始的原始轮次索引，计算时包含 SYSTEM 轮。

## 严格折外预测

[oof.py](oof.py) 使用 GroupKFold(4)，分组键为完整对话编号。每折 42,582 个训练 USER 轮，14,194 个折外 USER 轮。每一折都重新拟合原始 prefix 的 7 个 TF-IDF 向量器和 4 个 LinearSVC。训练词表、逆文档频率及模型参数都只从本折训练部分估计。原模型随机种子为 60284 加槽位序号。

完整训练集的每槽动作表只用来对齐输出列。训练折不存在的类别不能入选该折的第一名，原始分数存为负无穷。可靠度模型的逐候选数值特征对这些列和结构补位取 −8，排序仍以原始分数为准。

| 折 | 折外对话数 | 本折训练缺失的目标与来源 |
|---:|---:|---|
| 1 | 2,109 | taxi-leaveat 复制 taxi-arriveby |
| 2 | 2,109 | taxi-departure 复制自身，taxi-destination 复制自身，taxi-leaveat 复制 train-leaveat |
| 3 | 2,109 | 无 |
| 4 | 2,110 | 无 |

[train_oof.npz](../../experiments/refconfidence/train_oof.npz) 仅含 dialogue_id、turn、fold、prefix_scores。最后一项为 \(56,776\times4\times7\) 的 float32 数组，无原文、金标或权重。[oof_meta.json](../../experiments/refconfidence/oof_meta.json) 保存每折向量器维数、缺类、训练模式和版本。227,104 项折外首选动作中有 2,124 项错误。这些是第二级训练目标，不能用来证明第二级可靠度模型的泛化效果。

## 共享特征与模型

[fit.py](fit.py) 对所有 227,104 项等权训练，不丢弃容易判断的 NONE。两模型共用相同的 87 列特征，具体列名见[结果元数据](../../experiments/refconfidence/meta.json)。

- 本槽及第一、二名的动作类别，前三分数与间隔，各动作分数，NONE、直接陈述及最佳复制项的排名和间隔。
- 同轮四槽的分差、是否预测非空、最小分差、非空项数和配对槽的预测类型。
- 同一对话此前的同槽预测，包括上一轮、上一次非空、近期非空次数和距离。同轮特征一次计算完后才更新历史记录，历史中没有用户纠正或金标记录。
- 当前、紧邻系统语句及更早文本的词汇线索，已有出租车提及距今轮数，以及预测复制源与历史领域词是否相符。词表复用先前锁定的 prefix 正则表达式。不同对话之间不共享历史。

逻辑回归将五个类别列独热编码，其余列标准化，设计矩阵共 119 列。L2 正则化参数 C 为 1，Newton-CG 容差 \(10^{-8}\)，上限 500，实际用 13 次迭代。直方图梯度提升树按原生类别处理五列，学习率 0.065，固定 135 次提升，最多 10 叶，最小叶 55 项，L2 参数 12。两者均用种子 46917。最终动作预测来自全量训练拟合的原 prefix 模型。折外训练和最终部署的模型训练量不同，且个别罕见动作在一折中未见，存在分数分布变化的可能。

## 交付与回放

[dev.npz](../../experiments/refconfidence/dev.npz) 和 [test.npz](../../experiments/refconfidence/test.npz) 仅含原始 dialogue_id 与 turn 以及两个 float64 数组 logistic 和 learned。两数组分别表示逻辑回归与提升树的正确概率估计，保留小数点后 12 位。每行的四列按 taxi-departure、taxi-destination、taxi-arriveby、taxi-leaveat 排列。开发集 7,374 行、测试集 7,372 行。两个输出文件合计 773,815 字节，分数越低越需要核对。

| 产物 | SHA256 |
|---|---|
| plan.json | 8c7cc4126e0dfd46e2e40c6134933f95b1ac620415895a9073999bce58deab10 |
| fit_protocol.json | 87fda76a6e7658ef3e886526cd07155dc0b65fcef2851bdb6645e10eb661569f |
| train_oof.npz | de86d35eae7d261b91c67ae451fe413a4f7c3f287afe8bf39773b0022d11b860 |
| dev.npz | e50260ae02947a72c0c4697ab62d6756220457d1cc93349c02dabf800e1b3d58 |
| test.npz | 84fc7bb38b6436cb399958a4a772b416520029827aed6d20f7941a44a2a13f4f |
| meta.json | 931654b0c5fd0f4b68390e639d7367759a2011cc35cc4a1980213e340dc0ffaa |

从工作区根目录运行。第一条做结构与合成不变性检查。第二条只读重训两个可靠度模型并比对字节。第三条进一步重训四折原始模型并核查全部文件。读取 NPZ 始终使用 allow_pickle=False。

    python -B -m publiceval.refconfidence.audit
    python -B -m publiceval.refconfidence.replay --stage models
    python -B -m publiceval.refconfidence.replay --stage all

[审计程序](audit.py)已核对全部分组、缺失类别、历史索引、键序、类别表、分数维数、精度及范围。合成检查分别改变后续文本、其他会话和相应模型分数，较早轮的特征保持不变。[只读重放](replay.py)使用本机已有的官方数据和原始 prefix 排名，不覆盖实验文件。本机 Python 3.12.7、NumPy 1.26.4、SciPy 1.17.1、scikit-learn 1.5.1，两个折并行，其余 CPU 数值库单线程。

已实际执行只读重放的 oof 与 models 两个阶段。重新训练的四折决策分数、折外元数据、开发和测试分数以及可靠度元数据均与原五个文件逐字节相同。浮点结果是否可在其他软件版本或硬件环境完全一致地重放，尚未验证。
