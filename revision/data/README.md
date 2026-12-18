# SMCalFlow 2.0 时间表达探针

原始语料由 Microsoft Research Semantic Machines 公开，参见 [项目与数据许可](https://microsoft.github.io/task_oriented_dialogue_as_dataflow_synthesis/)、[TACL 2020 论文](https://aclanthology.org/2020.tacl-1.36/) 及[固定版本数据目录](https://github.com/microsoft/task_oriented_dialogue_as_dataflow_synthesis/tree/bbd16fe69687b1052a7b5937ee7d20b641f2e642/datasets/SMCalFlow-2.0)。原数据采用 [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)。本机缓存为未改动的 train 和 valid ZIP，文件哈希见[结果](../reports/smcalflow.json)。研究包只含程序和汇总结果，不分发语料或训练模型。

## 方法

- 排除 skip 轮和存在多个 Event.start_? 条件的程序。只收录两个窄模板。一类为明确字面时钟参数，另一类为带数值小时或分钟参数的 PeriodDurationBeforeDateTime、adjustByDuration 或 adjustByPeriodDuration。精确过滤式见[实现](../validation/smcalflow.py)。
- 标签来自人工标注的 Lispress 程序筛选。分类器只看单轮英文用户文本，统一大小写和空格，不输入语义程序或上下文。保留训练集内重复，评估时剔除与已选训练文本规范化后完全相同的 55 条。未排除近义模板重复，规则开发前看过部分验证例，因此这是探索性验证，不是盲测。
- 训练集 32,593 段对话的 133,584 轮中入选 4,732 轮（482 个偏移表达）。验证集 3,646 段的 14,751 轮中入选 548 轮，去除跨集重合后计分 493 轮（56 个偏移表达）。大量不适用的轮次未计入准确率。
- 比较始终猜时钟、英文时间词规则、字符 3 至 5 元组 TF-IDF 加平衡权重的线性 SVM。偏移表达为正类。实际使用 Python 3.12.7 和 scikit-learn 1.5.1。

| 模型 | 真阳性 | 假阳性 | 漏检 | 真阴性 | 准确率 | 偏移 F1 | 宏平均 F1 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 始终猜时钟 | 0 | 0 | 56 | 437 | 88.64% | 0 | 0.4699 |
| 时间词规则 | 55 | 9 | 1 | 428 | 97.97% | 0.9167 | 0.9526 |
| 字符线性 SVM | 55 | 5 | 1 | 432 | 98.78% | 0.9483 | 0.9707 |

## 能支持什么结论

这组文本对区分两类时间运算有明显信号，简单规则已很强。没有证据据此主张新的分类算法，也没有测试任何大模型。一次性“晚一小时”不代表今后必须永久联动，字面时刻也可能来自上下文。此数据切片没有下一轮反事实绑定标签，不能验证是否应当删除依赖边、是否能正确追问、是否可减少线上误执行。训练出的分类器不参与中文模块的决策。

在项目根目录运行下列命令。已有缓存时不发起下载，缺少文件时加 --download 即可从上述固定版本取得并检查哈希。

    python -m validation.smcalflow --download --out reports/smcalflow.json
