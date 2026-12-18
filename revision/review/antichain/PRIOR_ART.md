# 反链与预算冲突参数的文献定位

本轮检索日期为 2026-12-16。主问题是有向无环图上的加权顶点删除，要求所有剩余源汇路径的非负整数长度严格超过预算。参数来自**按源汇距离构造的违规关系**，与在输入图上直接求点覆盖有区别。术语和变量见[独立复核](README.md)。

## 已有结论

| 工作 | 已覆盖范围 | 与本题的关系 |
|---|---|---|
| [Baier 等，Length-Bounded Cuts and Flows，ICALP 2006](https://page.math.tu-berlin.de/~skutella/ICALP06-final.pdf#page=7)，论文第 685–686 页定理 5 及其后说明 | 有向或无向多重图上，当长度上界等于当前最短距离，长度受限边割、点割与对应流可高效求解。说明使用全部最短路构成的子图 | **直接覆盖**分支内最后一次求割。本题需另证的是选出多少例外、如何压缩以及为何每个剩余分支均无严格短于预算的路径 |
| [Cáceres，Minimum Chain Cover in Almost Linear Time，ICALP 2023](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.31/LIPIcs.ICALP.2023.31.pdf#page=1)，第 31:1 页 §1 | 概述 Dilworth 的反链定理和 Fulkerson 的二分匹配算法。链允许跳过原图中间点，等价于传递闭包中的路径 | **直接覆盖**最大反链、链覆盖与匹配之间的标准关系。需另证的是此处任意反链作为普通点均足够 |
| [Karp，Reducibility Among Combinatorial Problems，1972](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)，原文图 1，另见[图 1 影印](https://people.seas.harvard.edu/~madhusudan/courses/Fall2020/Lectures/L19-after.pdf#page=23) | 无向点覆盖的经典 NP 完全性 | 作为本文求精确参数 \(\kappa\) 困难性的归约起点。对一条未覆盖边分支选端点是基础算法，复杂度可直接由递归树计数得出 |

## 相近的长度受限割参数

- [Dvořák 与 Knop，Parameterized complexity of length-bounded cuts and multi-cuts](https://arxiv.org/pdf/1511.02801#page=2)，PDF 第 2–3 页定理 1、推论 1 和定理 2。长度界与树宽的联合参数可固定参数求解，树深也可单独计参，路径宽度单独计参则有困难性。所用结构来自输入图本身。
- [Bazgan 等，A More Fine-Grained Complexity Analysis of Finding the Most Vital Edges for Undirected Shortest Paths](https://arxiv.org/pdf/1804.09155#page=13)，PDF 第 13–14 页定理 7、8。无向正整数边长的删边问题有反馈边集参数的线性核，单位边长情形还有删除少量顶点变为若干不交团的固定参数算法。其特殊图结构不等于本题允许的零长弧、单向站点和例外点分支。
- [Bentert、Heeger 与 Knop，Length-Bounded Cuts: Proper Interval Graphs and Structural Parameters，ISAAC 2020](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.36/LIPIcs.ISAAC.2020.36.pdf#page=3)，第 36:3 页图 1 和 §1.2。综述输入图的结构参数，并报告反馈顶点数、路径宽度与最大度合计的困难性。其研究的标准问题为删边。
- [Kolman，On Algorithms Employing Treewidth for L-bounded Cut Problems](https://kam.mff.cuni.cz/~kolman/papers/L-boundedFPT.pdf#page=1)，PDF 第 1–2 页。研究树宽算法，并给出平面图上按长度界计参的结果。本文商图不要求平面性或小树宽。

**具体区别。** 输入私有图的点覆盖能覆盖每条违规弧，却可能完全漏掉通过被保留的覆盖顶点形成的冲突对。[第二族](README.md)甚至在私有点之间所有边都经过同一个中心时，给出原边最小覆盖无法支持本分支证明的例子。反过来，商图可有任意稠密的二分内部弧，只要这些弧在任何完整路径中最低都恰达预算，严格短路径的冲突图就为空。故参数不应描述成输入图点覆盖数的一种算法，也不能由此否认输入图点覆盖数可能支持别的算法。

**检索限度。** 使用 length-bounded cut directed DAG zero lengths、shortest path most vital edges structural parameter vertex cover、shortest path interdiction distance excess modulator、short paths interdiction antichain maximum matching、minimum chain cover transitive closure bipartite matching 等组合检索。以上论文提供已知算法部件与相近参数。在本轮定位并核对的定理中，尚未找到同样依据入口或出口替换失败构造违规可达关系、再由严格短路径筛选冲突并按双向最小覆盖计参的完整结论。检索未穷尽图阻断、预处理、约束满足与网络优化文献，不能据此声明首创。
