# 双字段探针的文献重叠核查

核查日期为北京时间 2026 年 12 月 16 日。主要使用英文网页、期刊作者版与预印本，检索词记录于末尾。文中的“未定位”仅指这次检索的范围。未查询所有付费库，未对所有引用文献逐项复核，也不能据此认定优先权。

## 一、已有内容应明确引用

1. [Nandy、Maathuis、Richardson，Estimating the effect of joint interventions from observational data in sparse high-dimensional settings，第 9 页定理 3.1，式 (4)](https://arxiv.org/pdf/1407.2451#page=9) 直接给出线性结构方程中双重干预的两个联合效应系数。本文把该向量与可自由指定的位移做内积，作为单个黑箱响应。式子本身应作为已有引理。更一般的阶数见[上一轮核查](../../review/cross/REVIEW.md)。
2. [Aigner、Triesch、Tuza，Searching for acyclic orientations of graphs，1995](https://www.sciencedirect.com/science/article/pii/0012365X9400281M) 是无环定向游戏的早期文献。本次检索可见索引，未能通过网页工具打开该出版商全文。下文具体定理均依据可读全文核查。
3. [Pikhurko，Finding an Unknown Acyclic Orientation of a Given Graph，2010，期刊第 121–125 页](https://pikhurko.github.io/E/Pikhurko10cpc.pdf#page=1) 的已知图定向游戏就是本文定理 1 扫描支持后剩下的任务。第 122 页定理 1.1 给出任意图 $c(G)\le(1/4+o(1))m^2$，其后加强说明首批可一次选取 $O_\epsilon(m^{3/2}\sqrt{\ln m})$ 条边，第二批只需至多 $(1/4+\epsilon)m^2$ 条。第 123–124 页命题 3.1 给出 $m\ge3$ 时有图达到 $\lfloor m^2/4\rfloor+1$ 或更多，已经排除了“平衡完全二分图对每个规模都最难”的猜想。第 123 页定理 1.2 的近似困难性针对给定图的 $c(G)$，不能直接用作未知支持模型、极值 $C_m$ 或线上工程的计算困难性证明。[预印本](https://arxiv.org/pdf/0904.1229)的页码略有不同。
4. [Alon、Tuza，The acyclic orientation game on random graphs，第 1 页](https://web.math.princeton.edu/~nalon/PDFS/tuza2.pdf#page=1) 研究随机支持图。本文随机算法先固定任意黑箱，再抽取试探顶点。两者的随机性来自不同对象。
5. [Banerjee、Richards，Sorting Under Forbidden Comparisons，SWAT 2016，第 22:2、22:10–22:11 页](https://drops.dagstuhl.de/storage/00lipics/lipics-vol053-swat2016/LIPIcs.SWAT.2016.22/LIPIcs.SWAT.2016.22.pdf#page=2) 明确允许仅恢复已知图的全部边方向，不要求存在哈密顿路径。定理 6 按禁比对数 $q$ 给出 $O((q+m)\log m)$ 的确定性比较上界。第 3 节也运用随机抽边和传递性。不能笼统说禁止比较排序都需要全序承诺。
6. [Goodman 三角形下界的一处明确陈述，第 4 页定理 2.5](https://arxiv.org/pdf/2502.15019#page=4) 给出 $3T\ge4e^2/m-me$。这是[BATCHES.md](BATCHES.md)中沿边计数的已有不等式。六组分块中的模线性构造也是经典思路。[Morris 教材定理 16.2.7](https://www.cs.uleth.ca/~morris/Combinatorics/html/sect_Latin-squares-MOLS.html) 陈述素数阶的全套正交拉丁方。本文只要四个斜率，斜率和非零斜率差与模数互素即可，正文附了适用于所取合数模数的直接证明。

## 二、近年文献中的条件差别

- [Choo、Shiragur，Adaptivity Complexity for Causal Graph Discovery，UAI 2023，第 1–2 页，定理 1](https://proceedings.mlr.press/v216/choo23a/choo23a.pdf#page=2) 已研究干预轮数与总次数。其输入包含观察本质图，目标是识别隐藏因果图。本文给每个实验只返回一个指定目标位移，并仅要求精确复现相关响应。不能直接借用前者的批次下界。
- [Behnezhad、Ferrante，Generalized Sorting via Four-Cycles，2026 年 11 月预印本，第 2 页](https://arxiv.org/pdf/2611.06745#page=2) 以及 [Mumey，Polynomial-Time Generalized Sorting via Compressed Error Isolation，2026 年 12 月预印本，第 1 页](https://arxiv.org/pdf/2612.06121#page=1) 的完整排序保证要求隐藏全序相邻元素均可比较。后一篇还专门说明其中预测子过程不要求这项承诺。本文真正需要对所有无环定向正确的恢复保证。全从左向右的完全二分图中，任一有向路径只有至多一条边，三点起就可能不满足承诺。不能用这些排序主定理推出本任务次二次的最坏保证。
- [Choi，Polynomial Time Optimal Query Algorithms for Finding Graphs with Arbitrary Real Weights，COLT 2013，第 1 页](https://proceedings.mlr.press/v30/Choi13.pdf#page=1) 的加性查询可以求整个点集内部或两个不相交点集之间的权值和。本文扣除单点后只看到一对端点的两个方向上一项线性组合，测量范围不同。

## 三、哪些是本次推导的候选贡献

- 单点未知时确定性三批首项的**上界**，由支持扫描加 Pikhurko 的既有结果就能很快推出。前两批的**下界**另需证明整个第一批可同时兼容任意全序，并利用第二批清单已经固定这一性质。
- 单点已知时，双非零扫描后做定向是自然上界。困难处是容许算法任意穿插单向和双向数值测量。对于单向首测，用缺边编码被测方向，才把“先扫描一次”的成本变成可证明的强制成本。该构造依赖有效支持事先未知。
- Pikhurko 期刊第 124–125 页已用按边抽样、对所有全序同时控制、挑选不相交端点、未定图三角形及图去除引理。本文依据该框架，改在颜色匹配的任意子集上统计见证总数，用冲突度至多 2 提取不共边的见证，再直接以三角形数界约束边数，推出显式 $O(m^{5/3}(\ln m)^{1/3})$ 余项。本文解释与该证明的差异，不断言对现有最佳界有所改进。
- 确定性两批最坏 $m^2$ 与随机两批最坏输入期望上界的比较，必须保留固定黑箱与再抽样的先后关系。一次抽一个顶点并查询关联比较的想法并不新颖。这里给的是它在支持还未知、所有额外探针都计费时的定量证明与程序。
- 本轮没有定位到直接同时涵盖上述单目标数值测量、任意带符号幅度、允许零位移切断入边、未知支持、无环约束、精确两批最坏代价的先前定理。这个结论不足以代替正式查新。

## 四、实际检索词

下列保留查询原文，含部分相近重查。检索结果依赖搜索引擎当时的可用索引。


- `sorting with forbidden comparisons worst case queries learn acyclic orientation known graph adversary complete bipartite tight n^2/4 number comparisons`
- `exact query complexity identifying acyclic orientation known graph worst case n^2/4 Aigner Triesch Bollobas Saks graph constrained comparisons`
- `generalized sorting DAG known edges unknown orientation query complexity adaptive sorting without forbidden comparisons bipartite graphs recent work 2026`
- `"unknown acyclic orientation" Pikhurko improvement upper bound 2025 2026 n^2/4 lower bound graph queries Aigner Triesch`
- `"Searching for acyclic orientations" graph queries exact n^2/4 extremal graph generalization Pikhurko conjecture 2025`
- `"acyclic orientation" "query" "Pikhurko" complete bipartite 2026 sorting n^2/4 non-hamiltonian recovery year`
- `recent improvement worst case graph unknown acyclic orientation forbidden pairs comparisons O(n²/4) exact Pikhurko Alon Tuza`
- `"Finding an Unknown Acyclic Orientation" "Pikhurko" lower +1 improvement maximum over graphs path Aigner Tuza conjecture 2026`
- `"Acyclic Orientation Game" strategists Tuza Pikhurko exact open problem adversary 2026`
- `arxiv 2026 "acyclic orientation" "forbidden" query sorting all edges orientations generalized sorting no Hamiltonian promise forbidden comparisons`
- `query complexity hidden graph discovery acyclic orientation directed weighted edges unknown support scalar linear measurement exact sparse comparison two queries compression triangularity`
- `Generalized sorting antichains acyclic orientation Pikhurko no Hamiltonian path 2026 comparison graph sorting profile forbidden comparisons approximation set cover orientation determination graph learning`
- `Alon Tuza Aigner Triesch searching for acyclic orientations of graphs 1995 optimal strategy complete multipartite exhaustive random graph pdf`
- `Pikhurko 2010 "acyclic orientation" determining edges sharp extremal lower bound n²/4 additive conjecture improvements 2026 site:arxiv.org`
- `mutually orthogonal Latin squares modular arithmetic gcd slope q smallest prime divisor coprime existence construction proof pdf`
- `Pikhurko 'unknown acyclic orientation' supersaturation O(n^{5/3}) n^2/4  comparison sorting Turan 2010 2025 2026 arxiv`
- `"acyclic orientation game" "Pikhurko" solution Aigner Triesch Tuza extremal order better bound forbidden comparisons conjecture`
- `"Pikhurko" "Aigner" acyclic orientations sorting query complexity Turán graph random triangle upper bound extremal 2026`
- `"acyclic orientations" "exhaustive graphs" Tuza searching o(n) correction 2026 O(n^2/4)`
- `site:arxiv.org generalized sorting "forbidden comparisons" bipartite edges randomized algorithm unknown oriented acyclic graph m²/4`
- `acyclic orientation query randomized pivots comparing edges sorted triangle Aigner sorting longest order two rounds random probes orientation edges unknown partial priority estimation forbidden comparisons`
- `"acyclic orientation game" randomized queries unknown order graph two rounds sort pivots Pikhurko Tuza n^2/4 2026`
- `adaptive rounds probe arbitrary real weighted hidden graph linear two queries acyclic orientation two rounds additive queries no edges pair oracle observations SEM identification intervention`
- `Goodman triangles lower bound 3T m(4m-n²)/n Cauchy common neighbors degree graph proof pdf`
- `query complexity identifying DAG edges weighted linear SEM response under single outcome intervention learning graph target soft and hard pairs queries algorithms active causal learning unknown weights`
