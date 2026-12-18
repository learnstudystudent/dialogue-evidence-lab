# CrossWOZ 当前轮请求项预测

在中文旅游对话中，用户究竟请系统查什么？本实验抓取每个用户轮次的 Request 槽名集合，并保留没有 Request 的轮次。目标是单轮集合预测，不等价于抽取修改字典、判断持续依赖或完成原数据集的完整对话状态追踪。数据出处见[官方仓库](https://github.com/thu-coai/CrossWOZ)与[原始论文](https://aclanthology.org/2020.tacl-1.19/)。

## 盲测协议

- 官方训练集 42,346 个用户轮的 Request 标注构成 55 个候选槽名。仅从训练部分了解任务和编写示例。常见槽直接列举，酒店设施的 37 个子类在提示中共用前缀，输出时必须恢复完整名称。
- [数据投影及固定系统提示](task.py)在读取验证集和测试集时先核对 ZIP 的 SHA-256，再按原始行结构白名单解码对话键、角色与话语。仅在遇到用户轮次时解码该条内容和紧邻的上一系统回复。模型看不到领域、目标、行为标签、后续回复、对话状态和其他轮次，也看不到对话键与轮次索引。读取器在训练集上对照常规完整 JSON 解析，逐一核对所有轮次，无差异。
- 按每段对话的原始 messages 下标从 0 编号。val 共 4,229 个用户轮，test 共 4,238 个用户轮。两者采用同一系统提示和解码器，所有输出文件冻结后才交给独立评分程序。本目录不读取验证或测试集的 Request 标签。
- 与前一阶段用人造题提取明确修改不同，本轮预测无需返回值、领域或其他动作。严格解析要求完整 JSON 字符串数组，每个成员都在训练槽名表内。集合去重并按字符串排序，空数组表示系统判断没有请求，非法输出统一标记 INVALID。没有同义词补救、正则修订、候选补全或自动回退。元数据保存候选表、模型文件摘要、源文件摘要和提示前后缀摘要。

## 运行方法

采用官方 [Qwen2.5-1.5B-Instruct](https://huggingface.co/Qwen/Qwen2.5-1.5B-Instruct/tree/989aa7980e4cf806f80c7fef2b1adb7bc71aa306) 的本机 safetensors，固定版本及校验沿用 [1.5B 下载程序](../phase3/fetch15.py)。无外部推理服务和远程代码加载。使用 Python 3.12.7、torch 2.9.0+cu128、transformers 5.4.0、requests 和 CUDA 显卡。实际解码为 BF16、64 条一批、贪心解码、最多 32 个新 token，遇模型终止 token 提前截断。按输入 token 长度组批，最后恢复原有对话和轮次顺序。小组前缀缓存仅包含固定系统提示与用户角色开头，独立的动态缓存按批重建，用户内容不跨样本传递。另用两条人工烟测样本核对同一共享前缀实现下批量与逐条贪心输出。

每行仅有以下字段。对话原文不写入预测文件。

| 名称 | 含义 |
|---|---|
| dialogue_id、turn | 字符串对话编号、messages 的 0 基索引 |
| raw | 实际生成文本，截断于 EOS 或长度上限 |
| slots | 严格解析的槽名集合，或 INVALID |
| new_tokens | 未计终止标记的实际输出 token 数 |
| confidence | 被选中 token 在各步条件概率的几何平均，未计终止标记，空输出取 0 |

置信度仅用于排序。语法标点和重复词会影响分数，不能把它解释为精确集合命中的校准概率。耗时统计包括各分片输入分词和推理，不含加载权重、固定前缀预填充及读取原始数据。显存统计为 PyTorch 分配峰值，完整过程另有驱动和缓存占用。

## 归档与复验

[验证集预测](val.jsonl) · [测试集预测](test.jsonl) · [验证集清单](val.meta.json) · [测试集清单](test.meta.json) · [推理程序](infer.py) · [核验程序](audit.py)

在项目根目录执行下列命令。第一条仅需标准库，不需要模型或数据集。第二条另核对数据集压缩包、训练词表及投影、验证和测试的每个标识符。原始数据位置约定为 data/crosswoz/{train,val,test}.json.zip。

    python -B experiments/crosswoz/audit.py
    python -B experiments/crosswoz/audit.py --archives

如需重新生成，准备官方数据文件与本机模型。模型不随研究包分发。缺少权重时可用下列第一条从官方源取得，后两条本机运行。请指定新输出目录，程序不会覆盖现有预测。不同软硬件下，浮点差异可能引起部分贪心生成变化。

    python -B experiments/phase3/fetch15.py
    python -B experiments/crosswoz/infer.py --outdir experiments/weights/crosswoz_replay
    python -B experiments/crosswoz/audit.py --archives --outdir experiments/weights/crosswoz_replay
