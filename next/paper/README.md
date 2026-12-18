# 《未配对端点下的对话证据选择》排版说明

[阅读 34 页研究稿](../output/pdf/evidence-under-budget.pdf) · [LaTeX 源文件](evidence-under-budget.tex) · [实验复现说明](../REPRODUCE.md)

已发布的 PDF 包含全部所用字体的子集、34 个书签和 66 个链接。可以直接离线阅读正文。参考文献中的外部链接需联网打开。此稿仍待同行评议。

从包含 next 的目录可在自有副本中编译。源文件为 UTF-8，采用支持 XeTeX 的 Tectonic、xeCJK、Microsoft YaHei 及其粗体、Arial 和 Consolas。本次在 Windows 上使用 Tectonic 完成多轮排版。初次运行时发行版可能需要下载宏包。

~~~powershell
tectonic --outdir next/output/pdf next/paper/evidence-under-budget.tex
~~~

替换字体、编译引擎或宏包版本可能改变分页和文件摘要。编译记录与实验结果互相独立。若要复核研究包的原始摘要，请先在未改动的解压目录运行下面的命令。

~~~powershell
python -I -S -B -X utf8 next/release.py
~~~
