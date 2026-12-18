# 为什么这项多页方法不能用 Wizard of Wikipedia 验证

逐条检查 [KILT 数据目录](https://github.com/facebookresearch/KILT#kilt-data-catalogue)里的 [Wizard of Wikipedia 开发集](https://dl.fbaipublicfiles.com/KILT/wow-dev-kilt.jsonl)。按 [KILT 的评分代码](https://github.com/facebookresearch/KILT/blob/main/kilt/eval_retrieval.py)，每个输出的 provenance 页 ID 去重后作为一个组，各输出作为候选。未与别的对话轮合并。

3,054 个唯一 ID，每条都有一个输出、一条出处、一张页面。相关页达到两张的有 0 条，不能在这里估计多页编码的成功比例。结果记为不适用。这与 [KILT 的任务设计](https://aclanthology.org/2021.naacl-main.200/)相符。该结论仅涉及此公开开发文件，不代表开放域对话总能靠一张页面回答。

因此停止在这一数据上主张多页编码收益。另用[多轮文档对话](../dialogue_history/README.md)检查同一文档内的多片段覆盖。二者评价单位不同。

[统计](summary.json) · [独立脚本](check.py)。执行以下命令只在缺少缓存时下载约 2.4 MB 的开发文件，仅导出计数与 SHA-256。

~~~powershell
python -B -X utf8 check.py --public
~~~

来源另见 [KILT 项目许可](https://github.com/facebookresearch/KILT/blob/main/LICENSE)和 [Wizard of Wikipedia 原任务许可说明](https://github.com/facebookresearch/ParlAI/blob/main/parlai/tasks/wizard_of_wikipedia/README.md)。原始对话未收进研究包。
