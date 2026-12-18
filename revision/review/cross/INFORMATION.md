# 信息论、图计数和对话评价的补充核查

2026 年 12 月 16 日。在[逐式核查](REVIEW.md)之外，主线对下列几类可能的重合独立检查。各行记录所查命题与处理决定。检索范围为公开英文论文、预印本与理论讲义。没有进入付费文库、内部评审或专利库。

| 问题 | 可核对的已有结果 | 处理 |
|---|---|---|
| 记忆最少需要多少比特 | [伊利诺伊大学课程讲义 §11.1](https://jeffe.cs.illinois.edu/teaching/497/09-communication.pdf#page=1) 给出单向通信的行区分法。[Context Compaction Theory](https://arxiv.org/pdf/2608.01326#page=1) 也将摘要与后续查询的最坏误差要求关联到单向通信复杂度。 | 不再主张不同响应行的对数本身是新界。这里的具体工作是找出哪些线性系统恰好给出同一行。 |
| 是否在有侧信息时仍最优 | [Side Information Design in Zero-Error Coding for Computing](https://www.mdpi.com/1099-4300/26/4/338) 区分编码端知道多少查询信息，采用概率、图和码率的表述。 | 本项目只处理固定定长、同一可行查询集、初值共享的情形。若业务限制使某些历史不可能遇到某些修改，按整个响应行去重可能不再最优。 |
| 给定总效应字母表如何计数 | [Gessel，Counting acyclic digraphs by sources and sinks，§1 引理 1](https://people.brandeis.edu/~gessel/homepage/papers/acyclic.pdf#page=1) 对新增源点及连接进行加权枚举。[Liskovets 的命题 1](https://arxiv.org/pdf/0804.2496#page=2) 覆盖着色源点的边界情形。 | 全输出的计数和仅使用单项改写的两个端点都有直接来源。一般式的研究候选是按到目标的截断距离选层，外加活跃列限制。源点容斥不是独立贡献。 |
| 已有多轮基准能否直接证明本模块有效 | [ChronoScope，ACL 2026](https://aclanthology.org/2026.acl-long.2133/) 研究时间范围的保留、切换及转移。[SMCalFlow](https://aclanthology.org/2020.tacl-1.36/) 的数据流支持对话修订。 | 两者均不能直接当成本次中文盲测的得分。本次按初始值相同、未来依赖不同构造可复算的反事实例子。没有将合成样本称为来自公开对话基准。 |

### 检索词

- deterministic one-way communication complexity identical rows equivalence classes distinct rows
- zero-error side information Witsenhausen characteristic graph encodings conditional graph entropy
- DAG counting recurrence labelled sources Gessel acyclic digraphs weighted recurrence
- directed acyclic graphs shortest paths distance layers labeled DAG source enumeration
- controlled update intent revision multi-turn dialogue changed constraint dependency memory
- total effects experiments intervention identifying linear causal networks overlapping controlled response

### 口径

核查中能直接对上的恒等式均从创新主张剔除。没有检到完全相同标题或公式不能排除等价表述。尤其是查询次数结果还应在自适应实验设计和数学信息复杂度方向继续独立审阅。
