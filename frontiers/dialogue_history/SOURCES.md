# MultiDoc2Dial v1.0 开发集与文档来源

本地核对日期为 2026 年 12 月 16 日。来源为 Song Feng、Siva Sankalp Patel、Hui Wan、Sachindra Joshi 的 [MultiDoc2Dial 论文，EMNLP 2021](https://aclanthology.org/2021.emnlp-main.498/)。[官方字段说明](https://doc2dial.github.io/multidoc2dial/data_readme.html)将 validation 指定为开发划分。[IBM 数据加载器第 160 行](https://huggingface.co/datasets/IBM/multidoc2dial/blob/main/multidoc2dial.py#L160)给出[官方 ZIP 直链](https://doc2dial.github.io/multidoc2dial/file/multidoc2dial.zip)。本脚本不运行远程代码。

**许可标注存在差异。** [IBM 数据卡页首元数据](https://huggingface.co/datasets/IBM/multidoc2dial/blob/main/README.md#L127)列为 Apache-2.0，[同一数据卡的 Licensing Information 段](https://huggingface.co/datasets/IBM/multidoc2dial#licensing-information)列为 Creative Commons Attribution 3.0 Unported。IBM 加载器源代码头部写明 Apache-2.0。这里保留两种标注，不据此判定原始内容的再分发许可。原始对话和文档仅保存在本机 `.cache`，不得随本次研究包分发。

## 读取与校验

在本目录运行 `python -B source.py --fetch`。若两个成员均已缓存，只校验并解析本机文件。缺文件才请求上述单个公开 ZIP，整包在内存中校验后仅解压下列缺失成员，不读取训练或测试成员，不写出 ZIP。校验失败时终止。运行 `python -B source.py` 则严格离线。仅使用 Python 标准库。

| 文件或包内成员 | 字节 | 本次实测 SHA-256 |
|---|---:|---|
| multidoc2dial.zip | 6,868,509 | `f0c034c249663d7b3cb08b19cf2cc2c3d101372485be982621d4711931a1ce00` |
| multidoc2dial/multidoc2dial_dial_validation.json | 6,940,151 | `ce063938b53d96f6128275d76c0ba967a435e3d865d011aaeb6461c2538b2ce4` |
| multidoc2dial/multidoc2dial_doc.json | 46,216,321 | `7205be05b7c260fd3c0eda4d98a4abddf7af66c364238f1be509aa139414012d` |

[source.py](source.py) 的 `load(offline=True)` 按上述成员顺序返回原始对话、文档两个字典，仅做字节校验和 JSON 解码。需要初次取数时显式使用 `load(offline=False)`。

## 结构检查

开发集的四个领域为 dmv、ssa、va、studentaid。共有 661 个不同的对话 ID、9,195 轮，文档集有 488 篇文档、35,659 个片段。

- `dialogue_json["dial_data"][domain]` 是对话列表。每段有 `dial_id`、`turns`，每轮含 `turn_id`、`role`、`da`、`utterance`、`references`。本划分各对话的轮号均从 1 连续递增。
- 每个引用提供字符串 `doc_id`、`id_sp` 和 `label`。通过 `document_json["doc_data"][domain][doc_id]["spans"][id_sp]` 定位，保留字符串键。13,422 个引用全部可以定位，其中 solution 9,042 个、precondition 4,380 个。
- 逐轮对文档 ID 与标签分别去重，各轮均有且仅有一个文档 ID、一种标签。同轮可以含多个片段。下表按轮计数。

| 角色 | solution | precondition | 合计 |
|---|---:|---:|---:|
| agent | 3,406 | 1,293 | 4,699 |
| user | 1,411 | 3,085 | 4,496 |

官方将这两个标签描述为条件背景与解答的模糊标注，格式也允许空引用。本划分没有空引用，不能将其推广为其他划分的保证。不同轮可引用不同文档，同一轮的多段引用不能直接当作多篇文档，亦未据此推断完整证据组、替代关系或实际检索效果。

## 补充复查所用的 train 成员

上述 source.py 只处理文档库和开发对话。后续的[方向复查](RECHECK.md)由另一个脚本 [recheck.py](recheck.py) 从同一归档仅读取 multidoc2dial/multidoc2dial_dial_train.json。成员 36,362,816 字节，SHA-256 为 c9a6ef2e0be22306429e0affa51c2ca164b2808a89a999e7756700170ed15d96。官方将这一份标为训练数据，此处只作另一划分复查。程序严格校验归档与成员，缓存缺失时可调用以下命令。

~~~powershell
python -B -X utf8 recheck.py --public
~~~

未将语料打包。开发与复查对话共享文档集，部分回复文本在两边重复。[复查汇总](recheck.json)同时给出按文本完全相同条件排除后的结果。
