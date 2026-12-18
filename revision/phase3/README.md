# 第三轮验收与复算

本轮最重要的结论见[研究方向审核](../reports/DIRECTION_AUDIT.md)。按“指定目标在所有允许改写下都安全”选出的字段，与按“记录完整”需要核对的字段不同。确认开销以字段计，同一句话可以同时确认多个字段。尚未证明对真实用户有净收益。

## 两个本地页面

- [逐例审核](audit.html)保留 120 道中文合成题在六种配置下的原话、草案、参考要求和差异类型。选“应问未问”可区分返回空表与擅自选值。三个带确认模拟的模型配置附有按同一候选池重算的对照。
- [算法演示](demo.html)提供订单、恢复依赖和显式锁定三例。切换“需要保证的内容”和允许的后续修改次数，就能看到询问项与反例如何变化。页面仅回放本地预计算状态，不连接业务服务。

在项目根目录使用 Python 3.10 或更高版本。默认的核心逻辑、冻结输出复算与结构化演示不需 GPU 或在线调用。

~~~powershell
python -B -X utf8 review_dialogue.py examples/order.json --budget 0
python -B -X utf8 review_dialogue.py examples/order.json --budget 1
python -B -X utf8 review_dialogue.py examples/locked.json --scope bindings
python -B -X utf8 verify_phase3.py
~~~

输入与校验见[本地接口](../review_dialogue.py)和[校验器](../engine/review.py)。候选必须先由模型、解析器或人工提供。只核对给定的分歧。默认值、依赖、字段是否允许联动、候选能否独立组合，均需要应用方确认。回答与预想不符时须重新计算。界面呈现的最优性范围以返回的 exact 和约束为准，不能将候选一致作为用户意图正确的保证。

## 验证分层

1. [模型评分](score.py)从[事先固定的核对协议](PROTOCOL.md)和原始输出重算，并对照[评分](../reports/phase3/mandarin.json)。[输入与标签](../experiments/phase3/README.md)由另一开发分支编写，属于内部合成题。4B 与紧凑提示均为探索性结果。
2. [确认模拟](confirm_experiment.py)用参考答案模拟被询问字段的回复，比较各预算的目标和表格错误。[方向复核](direction.py)直接代入每个允许的测试组合，与两个不同的算法核对并生成[逐例对照](../reports/phase3/direction.json)。这些额外对照在看到成绩后提出。报告中 4B 的 19 项对 52 项不能当成上线效果。复查界面由 [build_audit.py](build_audit.py) 离线生成。
3. [协议与复现脚本](../verify_phase3.py)默认在内存中重新计分，逐项核对保存结果。加入 --full 会执行大规模枚举、演示状态检查和第二轮回归。加入 --independent 同时运行独立反例、枚举和算法检查。默认均不下载外部数据。已解压的研究包还会逐一校验 SHA256SUMS.txt。
4. [公开语料部分](../publiceval/REPLICATION.md)是辅助检验。--public 需本地另有 SMCalFlow、CrossWOZ 和 MultiWOZ 2.2，及对应 Python 依赖。可通过下方前三条命令获取已固定的数据，然后执行验证。仅下载公开数据，无需重新训练大模型。原始语料、模型权重、第三方依赖、临时渲染文件均不随研究包分发。

~~~powershell
python -B -X utf8 -m validation.smcalflow --download
python -B -X utf8 -m publiceval.data
python -B -X utf8 -m publiceval.multiwoz.fetch
python -B -X utf8 verify_phase3.py --full --independent --public
~~~

[本机完整复验记录](../reports/phase3/replay.txt) · [算法枚举统计](../reports/phase3/verification.json) · [SMCalFlow 支持范围](../reports/phase3/coverage.json) · [辅助实验限制](../publiceval/REFERRAL_PROTOCOL.md)

## 保留的理论与证据

- [多父依赖判据与最坏修改宽度](../reports/PHASE2.md)、[最小区分试验](../formal/separator/README.md)、[已知图中固定表的可识别范围](../formal/provenance/README.md)。各定理假设有区别，不能把只允许覆盖时的结论套用于释放锁定或变化的默认值。
- [最少确认的英文理论稿](../output/pdf/confirmations.pdf)和[源文件](../paper/confirmations.tex)。在特定的独立候选及可改字段假设下讨论多项式可解情形、受限访问时的困难性和参数算法。参见[确认问题](../review/marked/CONFIRMATION.md)、[参数算法](../review/marked/FPT.md)及[独立反例](../review/antichain/README.md)。论文中的复杂度归约和 Python 代码不因相关引理已形式化而自动获得机器证明。
- [纠正与撤回的辅助研究稿](../output/pdf/calibration.pdf)和[源文件](../paper/calibration.tex)。限于模拟反馈、历史标记及已固定评分任务。第 9 页纳入了简单规则优于复杂策略的反例。两篇均为本地工作稿，未经投稿或同行评议。
- [Lean 重放记录](../reports/phase3/lean_all.txt)记录源文件摘要和逐模块内核重放。95 个模块及 248 个公理报告包含多处共享依赖和具体类型实例。不能把这些数字解读成独立原创定理数量。

具备 Lean 4.36.0 和相容 Mathlib 时，在项目根目录设置两个 PowerShell 变量再运行。$leanBin 指向含 lean 和 leanchecker 的目录。$mathlibPathFile 指向写有 Mathlib 搜索路径的单行文本文件。不提供 Mathlib 时跳过具体实数实例。脚本在独立临时目录重建，不信任工作目录中的编译产物。

~~~powershell
python -B -X utf8 formal/check_all.py --lean-bin $leanBin --mathlib-path $mathlibPathFile
~~~

黑箱查询批次数、一般槽位分类与置信度扩展冻结。其旧代码和负结果随包保留供复核，不再作为通用人机对话收益的依据。
