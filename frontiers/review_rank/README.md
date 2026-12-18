# 排名界独立复核

在本目录运行以下命令。默认只读，加 `--write` 仅重建本目录对应的 JSON。

```powershell
python -B stress.py
python -B public.py
```

[stress.py](stress.py) 只需 Python 标准库和相邻的待测代码。种子 20261216，4、5 页各抽 700 例，允许重复行、并列和负效用。对抽中的行列计数穷举全部合法分组。2,800 次单向前沿检查、1,400 次最短组长区间检查均通过。[记录和两个小例](stress.json)

[public.py](public.py) 需要 NumPy、含 `scipy.optimize.milp` 的 SciPy 和 [原比较](../comparison/README.md) 已建的两个缓存目录。它不导入项目代码，也不联网。枚举每个备选组的完成名次，保留两套排序各自最先完成的组、必要的最短组和全集，即可恢复所有可行名次对。固定行列计数时，另对每种组的出现次数建非负整数规划，逐个核验精确名次对。

6,666 题共 7,937 个题页对。[原结果](../comparison/results.json) 的 545 个字段全部吻合。[分项记录](checks.json) 包含核对字段数和摘要。185 次整数规划中，93 次可行解已取整并核验，92 次不可行由求解器报告。E5 从命中缓存复算，没有重新下载完整排名或复核上游每一行。

## 固定长度标记的复核

同样从本目录运行，依赖既有两处缓存，默认只做核对。完整口径与结果见[补充研究](../comparison/MARKERS.md)。

~~~powershell
python -B marker_check.py
python -B principal_check.py
~~~

[marker_check.py](marker_check.py) 独立枚举组的命中模式，对三组配对、五种标记、100 个深度核对 1,500 行，并对两种逐页标记核对有向的严格领先条件。[汇总](marker_checks.json)

[principal_check.py](principal_check.py) 对全零码按两条不可比极小组枚举逐页归属。对任何可行状态，若两边都命中，先各选一个命中极小组，若为同一组则再补另一个极小组。若仅一边命中，保留命中组及任意另一极小组。两边都未命中时，可任取两条。加入 U 可覆盖剩余项，不会改变命中状态。由此可用两条组恢复所有成对可能性。核验 32,412 个小组族、4,676 个编码与有序前缀对，另核对 254,100 个真实的配对深度实例。[汇总](principal_checks.json)
