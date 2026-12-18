# MultiWOZ 出租车四槽的当轮引用动作

本分支只区分**当前用户轮**是否直接陈述某项、从另一槽复制，或者没有该动作。预测对象是动作种类和复制来源字段名。即使本轮出现复制标注，后续更改来源字段是否应该触发联动仍未知。此任务也未预测文字跨度、实体规范值或真实撤回行为。

## 数据及隔离

采用 [MultiWOZ 2.2 官方格式](https://github.com/budzianowski/multiwoz/blob/fe0c8e65cfcd8462bd33c86e35f21addc84ca82b/data/MultiWOZ_2.2/README.md) 和[本地来源清单](../multiwoz/archives.json)。固定 Git 提交 fe0c8e65cfcd8462bd33c86e35f21addc84ca82b，保留官方 train、dev、test 对话划分。三个集合的对话标识互斥。每个 USER 轮都保留，包括与出租车无关的对话。预测前固定了[独立评分协议](../REFERRAL_PROTOCOL.md)和[预测协议](protocol.json)。先前同一语料的 requested_slots 任务不参与本分支特征、标签或评分。

[数据读取器](data.py)给每个用户轮生成独立的不可变文本前缀，只解码 dialogue_id、speaker 和 utterance，轮次号由遇到的说话轮数从零开始累加。对训练集，另用完整 JSON 顺序逐轮核对前缀和索引，随后单独构造训练目标。开发和测试分片只走文本前缀路径。未读取这些分片的 frames、状态、请求字段或其他标注。训练分片读取标签时遍历当前 USER 轮的 frames 中所有 slots 条目。

- 某槽没有条目，标签为 NONE。
- 有合法跨度且原文片段与标注值一致，标签为 LITERAL。
- 有 copy_from，标签为 COPY: 后接来源字段原名。即使源槽和目标槽同名，也保留明确的复制动作。
- 同槽同类重复折叠。训练中若遇异类碰撞、跨度错位、标注同时包含跨度和复制、两者皆无或字段所属服务异常，立即停止。已核对全部训练轮，没有上述异常或重复。保留了两次自身复制。独立评分中未见来源和异类碰撞按评分协议处理，预测阶段不解盲。

| 训练槽 | NONE | LITERAL | COPY 合计 | 槽内候选数 |
|---|---:|---:|---:|---:|
| taxi-departure | 55,588 | 602 | 586 | 7 |
| taxi-destination | 55,558 | 571 | 647 | 7 |
| taxi-arriveby | 56,137 | 395 | 244 | 4 |
| taxi-leaveat | 55,975 | 792 | 9 | 5 |
| 总计 | 223,258 | 2,360 | 1,486 | |

训练集共 8,437 段对话、56,776 个用户轮、227,104 个四槽判断。NONE 占绝大多数，单独报告总体正确率会掩盖复制来源错误。出发时间的复制训练例只有 9 项，4 个不同的目标与来源组合分别只有 1 项，不能仅凭这些稀有类别的少量观测作稳定泛化推断。

## 模型

[训练程序](fit.py)在完整官方 train 上分别训练两个特征版本，各四个 LinearSVC 多分类模型。未做内部按轮切分或留出集调参。所有向量器都只在训练集拟合，均为小写、对数词频、L2 归一化的 TF-IDF。下表按区块给出 n 元组范围、最小文档频数和归一化后的乘数。

| 视图 | 语句范围 | 类型 | 范围 | 最低文频 | 倍数 |
|---|---|---|---|---:|---:|
| local 和 prefix | 当前 USER | 字符 | 2–5 | 3 | 1.00 |
| local 和 prefix | 当前 USER | 词 | 1–2 | 2 | 1.00 |
| 仅 prefix | 紧邻的上一条 SYSTEM | 字符 | 2–4 | 4 | 0.42 |
| 仅 prefix | 紧邻的上一条 SYSTEM | 词 | 1–2 | 3 | 0.52 |
| 仅 prefix | 先前 USER | 词 | 1–2 | 4 | 0.47 |
| 仅 prefix | 更早的 SYSTEM | 词 | 1 | 4 | 0.30 |
| 仅 prefix | 当前与先前语句 | 词线索 | 1 | 3 | 0.75 |

local 只看当前用户语句。prefix 的最后一区块用冻结的词表和正则表达式从输入文本识别住宿、餐饮、游览、铁路、乘车、时间等线索，记录粗略出现顺序、当前与历史线索共现以及连续词组重复情况。该区块不使用标注、槽值表或模型生成的对话状态。两种视图分别有 66,172 和 156,612 维。相较于 local，prefix 同时增加历史文本和手写文本特征，因此两者差异不能直接解释为单独增加历史长度的因果效果。

分类器按一对其余类别训练，C 为 4，dual 为真，容差 0.0001，迭代上限为 6,000，种子为 60284 加槽序号。训练只用 CPU。采用第一与第二候选原始决策分数之差作为可信度。差值不等于校准后的正确概率。

## 预测接口

[dev.npz](../../experiments/referrals/dev.npz) 含 1,000 段对话、7,374 个用户轮。[test.npz](../../experiments/referrals/test.npz) 含 1,000 段对话、7,372 个用户轮。每个模型共覆盖 58,984 项。两个文件共约 2.94 MB，无原文、标签、词表权重或可执行序列化对象。

| 数组 | 形状及类型 | 意义 |
|---|---|---|
| dialogue_id | N，Unicode | 官方对话 ID |
| turn | N，int32 | 原始 turns 列表的零基位置 |
| local_scores、prefix_scores | N × 4 × 7，float32 | 按槽内标签表顺序排列，缺失列为负无穷 |
| local_confidence、prefix_confidence | N × 4，float32 | 最大值减次大值，减法按 float32 计算 |

[meta.json](../../experiments/referrals/meta.json) 的 slots 给出槽序，classes 以槽名为键。每槽以 NONE、LITERAL 开头，之后是按字典序排列的训练集复制标签。并列时按列序选择。下例从项目根目录读取每一个有效候选，不把补位列当作标签。

    from pathlib import Path
    import json
    import numpy as np

    p = Path("experiments/referrals")
    meta = json.loads((p/"meta.json").read_bytes())
    with np.load(p/"dev.npz", allow_pickle=False) as z:
        scores = z["prefix_scores"]
        for j, slot in enumerate(meta["slots"]):
            labels = np.array(meta["classes"][slot])
            values = scores[:, j, :len(labels)]
            order = np.argsort(-values, axis=1, kind="stable")
            ranked_labels = labels[order]
            ranked_scores = np.take_along_axis(values, order, axis=1)

## 复核

项目根目录下的前一条命令只读取原始分片、协议及冻结结果。后一条重新训练全部八个模型，比较压缩结果与元数据的字节，不覆盖现有结果。

    python -B -m publiceval.referrals.audit
    python -B -m publiceval.referrals.replay

[审计脚本](audit.py)核对数据和预测文件哈希、训练词表、候选列数、键顺序、补位、平分及间隔，并以合成例检查未来文本隔离、历史隔离、重复折叠和冲突拒绝。[完整回放](replay.py)需本地现成分片，环境为 Python 3.12.7、scikit-learn 1.5.1、NumPy 1.26.4、SciPy 1.17.1。第一次拟合和输出约用 81 秒。只读重训约用 77 秒，两个 NPZ 和 meta.json 均已逐字节复现。跨运行环境的逐字节一致性未作保证。
