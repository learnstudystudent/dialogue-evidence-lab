# 有序证据组的原创性审查

**双位图已有直接先例。** [Brito 等，§3.1–3.2、图 3](https://arxiv.org/pdf/2308.11734#page=7)（[2024 年期刊版](https://doi.org/10.1093/comjnl/bxae063)）在时序可达性中用两张位图存互不包含区间的起止位置，按第 $i$ 个 1 配对恢复。[Clarke 等，§4](https://cs.uwaterloo.ca/research/tr/1994/30/structxt.pdf#page=14) 早已在检索中指出两端排序相同。允许区间交叠。

## 其他足以限制新颖性主张的先例

- **组合结构**　$[i,j]\leftrightarrow e_i-e_{j+1}$，即 $A_n$ 正根偏序，反链对应 $n+1$ 点上的非嵌套划分。[Athanasiadis，§2、定理 2.4](https://doi.org/10.37236/1380) 给出对应和计数，[Panyushev，第 9 页](https://arxiv.org/pdf/0711.3353#page=9) 明写两列严格递增的端点。[Boldi 与 Vigna，第 10 页](https://arxiv.org/pdf/1510.03675#page=10) 允许空区间，故计 $C_{n+1}+1$。两人又在 [2026 年预印本，§3](https://arxiv.org/pdf/2610.41385#page=8) 把检索中的区间反链与 Dyck 路径直接联系起来。
- **存储对象**　固定证据项顺序、组作超边，符合 [Dhannya 等的 proper interval hypergraph 定义](https://arxiv.org/pdf/2301.00387#page=5)。[Acan 等，§6.1、定理 4](https://arxiv.org/pdf/1902.09228#page=9) 的 $2m+o(m)$ 位存 $m$ 个区间的相交图，不能据此恢复原坐标。
- **证据判分**　[FEVER 2018，§2.2](https://aclanthology.org/W18-5501.pdf#page=2) 已要求支持或反驳时完整命中任一组，另需标签正确，未要求组连续。[KILT，第 7 页](https://aclanthology.org/2021.naacl-main.200.pdf#page=7) 的 Recall@k 衡量完整来源组的比例，不能直接套用布尔结论。

## 可据此推导的精确界

固定 $n\ge1$ 个有序位置，允许闲置。每组非空，极小组族 $A$ 也非空。删去冗余超集只保留通过判定和极小组。非空区间的所有反链有 $C_{n+1}$ 种，排除空族后才是 $C_{n+1}-1$。

若可问任意 $|S|\le k$ 的集合，且仅返回是否包含某组，两族答案完全相同当且仅当其长度至多 $k$ 的极小组相同，因为这些组恰是允许查询中的极小通过集。只问固定排名的前缀时此论证失效。

记 $D(m,h)$ 为半长 $m$、高度至多 $h$ 的 Dyck 路径数。按[峰对应，图 6](https://arxiv.org/pdf/2212.11347#page=7)，用北、东步把 $[i,j]$ 放在峰 $(i-1,j+1)$，峰高为组长加一，高度 1 的峰不记组。故答案类别数为

$$M(n,k)=D(n+1,\min(k,n)+1)-\mathbf 1_{\{k\ge n\}}.$$

$k<n$ 时只含 $[1,n]$ 的族可产生全否，须保留空投影。[限高路径转移矩阵](https://arxiv.org/pdf/1303.2724#page=2) 和[枚举编码](https://isl.stanford.edu/~cover/papers/transIT/0073cove.pdf) 给出定长最小值 $\lceil\log_2 M\rceil$ 位，不含索引。已穷举 $1\le n\le8$、$0\le k\le n$ 核对。$n=4$ 时 $k=2,3,4$ 分别有 34、41、41 类，均需 6 位。

**建议定位**　可研究限定候选预算下的证据判分压缩，实测连续性、例外组开销和查询代价。以上推导不证明应用首创，也不保证可还原原始标注。
