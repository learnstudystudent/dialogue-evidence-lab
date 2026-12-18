# 用户改口盲测的本机语言模型对照

本目录只做预测。主线先冻结 48 条独立编写的模拟输入，再由预测程序读取无标签的 [holdout_inputs.jsonl](../phase2/holdout_inputs.jsonl)。评分由主线另行完成。预测端没有读取测试标签，也未用测试题微调、挑选提示或重标规则。这些题是小规模人工场景，不是线上用户日志。

## 输入、基线与输出

每行输入只允许 id、setup、edit、anchor、target、x、y、new_x 八个字段。初始意图用 D 表示保持相对差值，F 表示绝对值固定或仅一次使用差值，? 表示信息不足。预测阶段禁止从目标标签反推分类。解析只去除首尾空格及统一全角问号，数值模式要求整段为有符号十进制整数或问号。其他字符串按 INVALID 留存。未用规则覆盖分类结果。

| 实验 | 学习与输入 | 输出 |
|---|---|---|
| [字符基线](char.jsonl) | 1 至 3 元字符 TF-IDF + LinearSVC，C=1 | 三类决策分数及最大分对应的 pred |
| [BGE-small](bge_small.jsonl) 和 [BGE-large](bge_large.jsonl) | 冻结中文预训练编码器，提取最后一层首 token 的 L2 归一化向量，LinearSVC，C=10 | 三类决策分数及 pred |
| [Qwen 分类](qwen.jsonl) | 三个示例，输入初始说法、变量名和初值，独立生成 D/F/? | raw、pred、首步候选的 label_logits 与仅在三种候选中取最高分的 pred_restricted |
| [Qwen 直接回答](qwen.jsonl) | 同一个模型，另一次独立生成，提供初始说法、变量名、初值、修改说法和第一项新值 | direct_raw 和 direct，输出第二项新整数或 ? |

字符分类器与 BGE 的输入为变量名和初始说法。训练语料由 [stimuli.py](stimuli.py) 中 8 个背景、3 类意图、每类 10 个模板组成，共 240 条。它们是合成训练例，不是额外的自然数据。训练和测试的完整输入字符串交集为空。这个检查没有排除词汇和结构相近的情况。BGE 的两个版本是编码器，分类头在该训练集上分别拟合。Qwen 是生成式指令模型，未使用这 240 条样本训练。三示例固定提示与有监督分类的资源不同，不能把结果直接归因于某一架构或参数规模。

Qwen 使用官方聊天模板、单束贪心解码、批大小 8、最多 16 个新 token、FP32。模式和直接回答使用独立调用，同一输入的直接答案没有传给模式判定。模式判定没有读取后续编辑，也没有调用执行模块。编辑和初值由主线结构化给出，故 Qwen 直接回答测的是给定字段和改口后的判定与计算能力，不能衡量端到端的语义抽取。模式与直接回答模板可在 [stimuli.py](stimuli.py) 中逐字复查。

## 版本与复现

在项目根目录运行离线校验。只需 Python 标准库，可核对 4 份预测、输入及源码哈希、标识符对齐和分数决策，不需要模型和测试标签。

    python -B experiments/verify_models.py

本机环境为 Python 3.12.7，torch 2.9.0+cu128，transformers 5.4.0，scikit-learn 1.5.1，NVIDIA GeForce RTX 5070 Ti Laptop GPU。常规推理只读取已缓存模型，使用 local_files_only 和 safetensors，禁止远程代码。预测脚本还导入 requests，用于可选下载脚本的文件校验函数。

    python -B experiments/verify_models.py --rerun

若在另一台机器上没有模型，按需运行下列下载与复验命令。下载只请求公开的权重、许可、词表和配置文件。单独的模型文件目录 weights 不放入研究压缩包。核验器会重跑并比较类别、直接整数和原始生成文字。不同硬件及库版本下的浮点分数可能存在微小差异。

    python -B experiments/fetch_qwen.py
    python -B experiments/fetch_bge.py
    python -B experiments/verify_models.py --rerun --bge-cache experiments/weights/hub

单项运行示例如下。为保护已归档预测，指定独立输出文件名。

    python -B experiments/predict.py --model qwen --inputs phase2/holdout_inputs.jsonl --out experiments/weights/rerun.jsonl

权重与来源：

- [Qwen2.5-0.5B-Instruct](https://huggingface.co/Qwen/Qwen2.5-0.5B-Instruct/tree/7ae557604adf67be50417f59c2c2f167def9a775) 的 safetensors 文件为 988,097,824 字节，SHA-256 与官方版本元数据一致。7 个辅助文件核对 Git blob ID。见 [Qwen 清单](qwen.meta.json)。
- [BAAI/bge-small-zh-v1.5](https://huggingface.co/BAAI/bge-small-zh-v1.5) 与 [BAAI/bge-large-zh-v1.5](https://huggingface.co/BAAI/bge-large-zh-v1.5) 来自本机已有的 Hugging Face 快照。large 的配置和 tokenizer 取自 79e7739b 开头的快照，safetensors 取自同仓库 0cc67d9f 开头的快照。本机没有复用旧格式的 pytorch_model.bin。精确版本和所有必要文件的 SHA-256 见 [BGE 文件清单](bge_files.json)。两款编码器加载报告中均出现额外的 embeddings.position_ids 项，没有报告缺少要训练的参数。
- 每个 .meta.json 还记录了批大小、源码摘要、输入摘要、预测摘要及运行环境。runtime_seconds_including_load 含加载和校验权重等耗时，并非线上每次响应时延。脚本采用本机标准文件缓存。重新下载 BGE 的入口供无缓存环境使用，本次未重复下载。

单父 4 组各 48 条预测在同一台机器另外回放一次，类别、输出和分数一致。Transformers 在 Qwen 0.5B 上提醒缓存中的温度与采样参数对贪心解码无效，并提示在 generation_config 外传递返回分数参数的写法将弃用。本次固定版本实际完成两轮计算，贪心解析与限三种候选的首步排序在 48 条中一致。模型估计不是统计显著性或工业部署证据。

## 独立多父依赖场景

[multi.py](multi.py) 使用另一批 [48 条无标签场景](../phase2/multi_inputs.jsonl) 与相同的本机 Qwen 权重。两个分支看到相同的字段、初值、完整有向依赖和系数、目标、初始说法、用户修改及两道相同背景的自制演示。系统仅改变输出任务说明和演示答案。A 直接生成新整数，B 只提取本轮明确指定的字段及其绝对值。B 也必须保留明确重申的原值。B 的执行和最终计分由主线另行完成。预测端不读取标签，未在测试集调整模板，正式预测各执行一次。

两者均贪心解码，最多 80 个新 token，批大小 8，FP32。所有输出原文保存在 [multi.jsonl](multi.jsonl)，对应 [multi.meta.json](multi.meta.json)。直接回答去掉首尾空白后要求整个字符串为有符号十进制整数。B 要求完整 JSON 对象，拒绝重复字段、未知字段、非整数、布尔值、文字解释和代码块。额外的已知字段或漏掉必需字段在语法上可能合法，需留给语义评估。未按规则修正模型输出。

本次 A 的 48 份输出全部可解析为整数，B 的 46 份输出满足严格 JSON 格式，另两份标为 INVALID。可解析只代表格式通过。计算最终正确率应保留全部 48 例。只复核原始输出和解析结果、输入及源码哈希时，不调用模型，该命令仍依赖 requests 模块。

    python -B experiments/multi.py --verify-only

权重已准备好后，可在独立的输出路径复现。程序拒绝覆写原始预测。

    python -B experiments/multi.py --out experiments/weights/multi_reproduction.jsonl

此项实验只考查**已知结构与初值**时两种任务分解的区别。依赖图和系数由题目明确提供，未评估从任意用户文本抽取整个依赖网络。相同输入下，两个分支的答案格式、生成长度和子任务难度仍有差异，不能将得分差异归为单一算法因素。
