# 先行研究对照

北京时间 2026 年 12 月 16 日核查。页码通常指链接 PDF 的物理页，期刊页另行注明。本轮优先查找能直接推出候选定理的先例，尤其对照原文的观察对象、动作限制、最坏或一般位置参数，以及计费单位。英文检索词见[检索清单](SEARCH.md)。未穷尽付费数据库、所有前向引文及其他语种。不能据此声称首创或排除等价先例。

## 结论先行

| 候选表述 | 重叠判断 |
|---|---|
| 首次以仿射源到输出的带标记路径判别差异 | **不成立。** 结构故障检测已用至少一条故障边的游走。它以一般位置参数和离散时间输出为对象。 |
| 首次将常数路径求和以消除抵消，再判断非零单项式 | **不成立。** 全局每变量一边的代数分支程序文献已经给出这种递推。 |
| 首次证明极小支持与极小单项式一致 | **不宜主张。** 布尔可靠性中有直接先例，带符号向量版本由子集求和的三角结构立即推出。 |
| 首次把同一标签的共同后态合并成一条收费边再求最小割 | **不成立。** 正则路径查询韧性的自动机证明已经直接使用这一构造。 |
| 首次以顶点覆盖证明最小确认问题困难 | **不宜主张。** 全零输入的单调二项析取式证书与顶点覆盖的对应已有明确证明，长度受限割和标签割也已有困难性结果。 |
| 精确仿射模型中，仅 $k+1$ 个允许的共享动作就能编码任意固定 $k\ge1$ 的困难性，而单步可激活前驱时对所有预算均可解 | **本轮重点候选。** 已给两种原方程归约、边界反例和独立核查。未在下列核读原文中定位同样的合并结论。 |
| 全局读一次、私有投影、有序全局读两次之间的两个严格包含 | **独立推导，优先权未定。** 需保留按全图变量边计数的定义。 |

## 一、控制、故障诊断和因果机制

**最接近的结构检测。** [Ghosh、Kara、Ozay，Structural detectability of faults in discrete-time affine systems，第 2–3 页定义 1–2 和定理 1，第 6 页算法 1](https://web.eecs.umich.edu/~necmiye/pubs/GhoshKO_cdc18.pdf#page=3) 把故障表示为对系统矩阵、仿射项和输出矩阵的增量。图中区分名义边和故障边，判据正是从仿射输入到输出、至少经过一条故障边的游走。结构检测针对几乎所有参数实例，并且区分要求对所有初值能够在有限时域看到差异。当前任务固定精确系数、静态重算和可删减动作子集。原图有符合条件的游走，仍可能发生[数值抵消](BOUNDARIES.md)。因此应明确引用先例，并解释为什么必须先计算 $H$ 与 $W$。

**传递函数与不确定参数。** [Hecker、Varga，Generalized LFT-based representation of parametric uncertain models，第 1 页式 (1)–(3)](https://elib.dlr.de/11913/1/hecker_ecc03.pdf#page=1) 给出标准上线性分式变换。令 $Z$ 是动作指示变量的对角阵，$h_e=H_{s(e),t}$，当前未比较输出正好可写为

$$
b_t+rZ(I-WZ)^{-1}h .
$$

代入其标准式即可。严格上三角使几何级数有限。这个代数表示属于已有框架，文中没有据此给出本任务的确认成本判据。[Zhang 等，Generic Detectability and Isolability of Topology Failures in Networked Linear Systems，第 4 页定理 1、第 6 页定理 2](https://arxiv.org/pdf/2005.04687#page=4) 分别给出固定系统的传递函数扰动判别及拓扑故障的一般位置距离判据。该距离比较的是网络传递条件，不能直接作为允许共享动作数。

**最少测试、观测与控制。** [Commault、Dion，Optimal sensor location for fault detection and isolation in linear structured systems，第 2–3 页及定理 1](https://skoge.folk.ntnu.no/prost/proceedings/ecc03/pdfs/168.pdf#page=3) 用顶点不交故障到输出路径组描述传递矩阵的一般位置秩。[Sampath、Lafortune、Teneketzis，Active Diagnosis of Discrete-Event Systems，第 908–909 页](https://web.eecs.umich.edu/~teneket/pubs/ActiveDiagnosisOfDES-1998.pdf#page=1) 在部分观测系统中设计保证闭环语言可诊断的控制器。[de Bontridder 等，Approximation algorithms for the test cover problem，PDF 第 4 页](https://pure.tue.nl/ws/files/2021610/559540.pdf#page=4) 要用测试将每一对不同对象区分开。这里确认名义解释后只需要保证所有剩余候选相对名义端无目标差异，未要求测试结果识别每份隐藏解析，也没有优化追加传感器的位置。

**局部机制与路径效应。** [Budhathoki 等，Why did the distribution change?，第 2 页定义 2、第 4 页第 4 节](https://arxiv.org/pdf/2102.13384#page=2) 通过替换选定站点的条件机制定义改变后的联合分布，再用 Shapley 归因。取退化条件分布就能表达确定性局部替换。[Singal、Michailidis，Axiomatic effect propagation in structural causal models，JMLR 2024，第 23 页注 5、第 25 页定理 6](https://www.jmlr.org/papers/volume25/22-0285/22-0285.pdf#page=25) 解释线性结构方程中的路径权与效应归因。两文都说明局部替换和路径传播有成熟先例，所求归因量不同于最低成本的私有字段确认。

## 二、代数分支程序和极小支持

**已有按常数段消除抵消的直接递推。** [Mahajan、Rao、Sreenivasaiah，Monomials in Read-Once/Twice Formulas and Branching Programs，第 6 页引理 2–3，第 7 页定理 2–3，第 9 页定理 6](https://www.cse.iitm.ac.in/~bvrr/conf/mfcs12.pdf#page=6) 研究全图变量至多出现一次的算术分支程序。令 $c(u,v)$ 为两点间子程序的常数项。引理 2 按路径上最后一条变量边分解多项式，引理 3 检查常数项非零后递推单项式数。反复展开引理 2，就得到多条变量边之间的常数段乘积。定理 6 判断是否存在被给定单项式整除的非零单项式。对每个私有变量单独询问，再取析取，已经足以在该模型下判断有没有含私有变量的项。原文复杂度结论使用其算术模型，本文仅据此对照结构，不把并行复杂度直接搬到实数输入。

[Jansen、Qiao、Sarma，第 4–6 页定义 1、引理 3](https://arxiv.org/pdf/0912.2565#page=5) 中的偏导分解也能短推同一乘积公式。他们在 [FSTTCS 2010，第 299 页](https://drops.dagstuhl.de/storage/00lipics/lipics-vol008-fsttcs2010/LIPIcs.FSTTCS.2010.296/LIPIcs.FSTTCS.2010.296.pdf#page=4) 按全图变量边出现次数定义读取次数，并另行要求变量顺序。使用这套定义才能陈述[严格包含的两个例子](ALGEBRA.md)。[ITCS 2026 的 read-once oblivious 模型](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.9/LIPIcs.ITCS.2026.9.html)允许同一层中多条边都依赖同一变量，不能由这两个例子推断其表达能力下界。

**极小支持。** [Marichal，Structure functions and minimal path sets，第 1 页及第 3 页推论 2](https://arxiv.org/pdf/1401.0803#page=3) 已明确把半相干系统的极小路径集识别为多项式项支持的包含极小元。当前数值目标差无需单调性，极小性直接来自子集格上的求和与逆变换。面向实值、负值、向量和向下封闭族的推广很短。

**至少有一个私有动作的最短路。** [Barrett、Jacob、Marathe，Formal-Language-Constrained Path Problems](https://epubs.siam.org/doi/10.1137/S0097539798337716) 的正则约束路径方法可用两状态自动机识别某一类标记至少一次。[Wagner、Pratapa、Murali，第 3.1 节](https://pmc.ncbi.nlm.nih.gov/articles/PMC6612893/) 给出可读的乘积图构造。前者网页 PDF 文本抽取乱码，具体构造按后者可读全文复核。图上的带标记最短路本身属于标准方法。

## 三、最低确认与先行最小割

**解释与诊断的击中对偶。** [Ignatiev 等，第 2 页定理 1](https://alexeyignatiev.github.io/assets/pdf/inams-kr21-ea.pdf#page=2) 给出归因解释与对照解释之间的极小击中集对偶。[Pill、Quaritsch、Wotawa，第 1 页](https://www.papers.phmsociety.org/index.php/ijphm/article/download/2363/1336#page=1) 回顾模型诊断中的冲突与极小诊断对偶。把当前每个私有字段编码为“其替换是否允许”，将有害性定义为存在一个发生目标差异的合法配置，可得到关于允许字段集合的单调布尔函数。最小确认正是其全禁用输入上的最便宜零证书。求某个包含极小证书和求最便宜证书是不同目标，参见 [Marques-Silva 等，第 4 页定理 1](https://alexeyignatiev.github.io/assets/pdf/msgcin-icml21-preprint.pdf#page=4)。

**最直接的门边先例。** [Amarilli 等，Resilience for Regular Path Queries，v4 第 11–12 页，引理 3.19 与定理 3.15 的证明](https://arxiv.org/pdf/2412.09411#page=11) 已经证明同一字母的转移若后态相同，就可用空转移把入口合并，再使用唯一带该字母的转移。求韧性时，该唯一转移对应有限容量，空转移和接入边取无穷容量，再做最小割。将私有字段作为字母，所有共享与连接步骤作为空转移，保留是否已经出现私有动作的状态。对正整数价格可取只有一个点的数据库，每个字母对应一条自环，重数为其价格。该论文的乘积网络此时就给出本问题合并后的割网络。有理数成本可直接用有理容量，或按共同分母缩放。真正需证明的是[数值响应如何保证合并合法](CONFIRMATION.md)，以及带计数预算时何时还能消去计数状态。

[Freire 等，A Characterization of the Complexity of Resilience and Responsibility for Self-join-free Conjunctive Queries，第 17 页 Fact 3.18 的证明](https://arxiv.org/pdf/1507.00674#page=17) 也把摧毁全部线性查询见证转成分层网络上的最小割。与这里的证书阻断相似，其数据单位为关系元组。

## 四、为什么预算和跨字段约束改变结论

**标签重复会产生不合法的拼接。** [Zhu、Yang，Label Cuts in Layered Automata，2026 年预印本，第 4–5 页定理 1、图 1 与定理 2](https://arxiv.org/pdf/2610.00121#page=4) 将同位置同值的多条转移按一个标签计费，明确讨论跨状态合并可产生虚假路径，并证明其一般形式的 NP 完全性。[Zhang 等，第 1 页](https://pages.cs.wisc.edu/~jyc/papers/label-cut.pdf#page=1) 也研究删一个标签即删一组边的带权割。当前未限预算时可证明所有私有转移具有共同后态。限制预算后，同一私有字段在不同计数状态上的后续行为可能不同。

**长度受限割已有困难性。** [Baier 等，ICALP 2006，第 5–6 页定理 3 及引理 1](https://page.math.tu-berlin.de/~skutella/ICALP06-final.pdf#page=5) 给出普通路径长度限制下顶点割的困难性及从顶点覆盖的归约，另见[期刊版第 2 页](https://page.math.tu-berlin.de/~skutella/TALG2010-final.pdf#page=2)。[Erbacher 等，Directed Multicut with linearly ordered terminals，第 9 页命题 6](https://www.cs.ucr.edu/~trentj/papers/multicut.pdf#page=9) 给出三终端有序割的困难性。两者说明多种受限路径阻断都可能困难。这里的预算只计共享项，私人字段步骤消耗零预算却可以付费删掉，共享项本身不能删。原文的普通长度阈值不能直接当成本模型的 $k$。

**顶点覆盖与布尔证书。** [Allen 等，Evaluation of Monotone DNF Formulas，第 7 页定理 4.2 的证明](https://www.cs.cmu.edu/afs/cs/user/srallen/www/papers/dnfeval.pdf#page=7) 已经把每条边对应一个二元合取项，指出全零赋值上的最小零证书等价于最小顶点覆盖。本轮[固定预算归约](CONFIRMATION.md)给出这种布尔函数怎样在指定的仿射动作体系中实现，包括只允许 $k+1$ 个公共动作和有符号二元方程下的硬赋值版本。仅证明一个抽象布尔零证书困难，不能自动推出受限的动作方程也能表示它。

**跨字段禁配。** [Kováč，第 3–4 页定理 1 与顶点拆分](https://arxiv.org/pdf/1111.3996#page=4) 及 [Kolman、Pangrác，第 6 页定理 3.2](https://kam.mff.cuni.cz/~kolman/papers/fpath3.pdf#page=6) 给出避禁路径的 NP 困难性。[独立归约](HARDNESS.md)将其编译成共享动作只能置零、唯一私有动作只能置一且入度二的原始方程。这个问题是寻找一次合法区分，与最低确认集的预算困难性分属两个决策问题。

**参数化加强。** [Baier 等，ICALP 2006，第 7–8 页定理 5](https://page.math.tu-berlin.de/~skutella/ICALP06-final.pdf#page=7) 已经给出长度上限等于最短路长时的割与流结论，并明确使用最短路子图。[Dvořák、Knop 的定理 1 及推论 1](https://arxiv.org/pdf/1511.02801#page=2) 涉及长度上限配合树宽、树深等参数。[Kolman 的定理 3](https://kam.mff.cuni.cz/~kolman/papers/L-boundedFPT.pdf#page=6) 涉及平面图及长度上限。[Bazgan 等，第 1–2 页及定理 1](https://arxiv.org/pdf/1804.09155#page=1) 讨论正边长无向图上的最短距离增加量与删边数。[本文 FPT 小节](FPT.md) 的核心是按首段替换条件识别例外前驱、枚举其状态、在每个分支中压缩固定保留的站点，再把残余路径归约到已有最短路割。所查文献未直接列出该参数，未核实其优先权。

## 五、建议保留的最小主张

本轮可提交进一步审查的组合是精确数值替换系统的带标记响应、以确认字段为计费单位时的正确后态合并、任意正共享预算下仅 $k+1$ 个共享选项的困难性，以及前驱可激活时的强制项和剩余顶点割。已有文献覆盖其多个独立部件，尤其是常数段非零判据和同后态门合并。上述证据不能保证这一组合在所有相邻学科中尚无等价形式。
