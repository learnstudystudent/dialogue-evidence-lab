# 补充材料

[主验收记录](nlp-evidence-20261216-acceptance.md)保留证据选择阶段的判定和运行摘要，下载地址改为 GitHub 发布页。历史版本的源文件与数字保存在三个主目录中。

- [三段只能选一段](endpoint-risk.html)为早期交互例子的独立离线版本。调整联合表后检查行和与列和。
- [路径穷举](check_paths.py)检查小规模交替路径界与逐路套用更小系数的反例。只用 Python 标准库。
- [随机搜索](search_h4.py)和[小规模搜索](small.py)是发现候选反例时使用的浮点探索脚本。参数分别为最大宽度，以及最大宽度、位置数和费用开关。后者以至少 5 个位置运行。示例为 `python supplement/search_h4.py 4` 和 `python supplement/small.py 4 6 0`。需要 NumPy 和 SciPy，搜索可能较慢。脚本中的 `fake` 指逐对取最坏值的替代目标。正式结论以[精确证明](../next/mixed/BOUNDARY.md)为准。
- [对话修改](demo_test.py)、[审核页](audit_test.py)和[四项对照](frontier_test.py)为早期浏览器回归测试，已适配仓库路径。截图只写入本地 tmp。安装 Python Playwright 后，可用环境变量 CHROME_PATH 指向 Chrome 或 Chromium。若未指定，优先尝试 Windows 上的常用 Chrome 路径，其余情况由 Playwright 寻找浏览器。

在仓库根目录运行以下可选测试。

~~~bash
python -B -X utf8 supplement/check_paths.py
python -B -X utf8 supplement/demo_test.py
python -B -X utf8 supplement/audit_test.py
python -B -X utf8 supplement/frontier_test.py
python -B -X utf8 next/test_portal.py --browser --api
~~~
