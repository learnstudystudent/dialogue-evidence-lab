# 从独立的 next 目录开始复核

在 Windows PowerShell 里进入包含 `next/` 的父目录。保留目录名和文件换行，尤其是按原始字节校验的 `decision/PROTOCOL.md`。首选解压后的独立副本。无需旧工程、`frontiers`、账号或远端推理。首次获取公开原件、软件和模型需要联网，下面的核验入口不会下载这些内容。

本版入口为 `python -I -S -B -X utf8 next/verify_all.py`。新增稳定性、近似算法、完整原段保护、固定阅读器和压缩包验收见**第 7 节**。第 1 至 6 节保留前一批实验的重放路径。

## 1　先判断现有证据能核到哪一步

```powershell
python -B -X utf8 next/verify.py
```

这条命令仅用 Python 标准库。它检查 Python 语法、研究文件中记录的摘要、Lean 源码与既有日志，实际运行小型区间编码、解码和回退用例，交叉核对公开汇总中的分母、配对胜负、迁移审计、历史干预与排队结果。它没有读取原始样本、重新拟合、重采样置信区间或启动 Lean。默认命令的逐行输出见 [replay.txt](replay.txt)。

默认入口会执行 [六位置反例](mixed/boundary.py) 的精确分数验证，枚举合法表和动作，分别核对两种博弈的上下界证书。宽度 4、5、6 的真实最优值和替代目标最优值依次为 `5/6 < 6/7`、`2/3 < 3/4` 和 `4/5 < 5/6`。可单独运行 `python -I -S -B -X utf8 next/mixed/boundary.py` 查看每个样例。

也可单独运行 `python -B -X utf8 next/test_portal.py`，核对页面内容、数据引用与本地链接。

| 入口 | 输入 | 成功说明 |
| --- | --- | --- |
| `verify.py` | 仅本包 | 上述检查一致。按汇总核算的数字仍依赖发布者保存的统计量 |
| `verify.py --tests` | 本包与科学计算库 | 运行额外的离线测试、穷举或数值比较，无需语料、E5 权重或 Lean |
| `verify.py --public 组名 …` | 下文对应的本机缓存 | 该组指定脚本的重放全部通过。复用已有分数或向量的步骤不验证其训练过程 |
| 分阶段重建 | 公开原件、固定模型、训练环境 | 重新构建数表、拟合与解码，可独立检测训练漂移 |
| Lean 单独复核 | Lean、leanchecker、已编译 Mathlib | 重新编译源文件并重放证明 |

`--public` 不带组名会依次运行全部已列出的缓存组。也可以一次给多个组名。每步以独立 Python 进程运行。脚本用审计钩子拦截 Python 的常规联网请求与项目文件写入，首次缺失缓存或不匹配即以非零状态停止。`--tests` 和 `--public` 都不会自动训练研究模型。不要使用 `-O`、`-OO` 或设置 `PYTHONOPTIMIZE`。

**本次验收范围**　默认命令已在隔离的 `next/` 副本中以 `-I -S` 运行，禁止读取 `.cache` 与旧工程目录，并拦截 Python 的文件写入与联网请求，换行统一为 LF 后与发布日志一致。另在无缓存副本中通过全部 19 个 `--tests` 脚本。在具备原始数据和数值缓存的工作区，按第 5 节的 8 组分别核验了 31 个重放命令。此次验收未下载原件、重新训练模型或调用 Lean 编译器。下文的首次环境配置与重训流程按本地源码和实验记录整理。

## 2　准备研究环境

主实验使用 Windows x64、CPython 3.12.7、NumPy 1.26.4、scikit-learn 1.5.1、Numba 0.60.0 和 SciPy 1.17.1。E5 环境使用 PyTorch 2.9.0+cu128 与 Transformers 5.4.0。直接依赖与若干关键间接依赖见 [requirements.txt](requirements.txt)。该文件不固定驱动程序、操作系统或全部传递依赖。以下命令假定已有 Python 3.12，可用本机 3.12.7 的解释器路径替换 `py -3.12`。新环境与发布目录分开。

```powershell
py -3.12 -m venv .venv-next
$PythonExe = (Resolve-Path .\.venv-next\Scripts\python.exe).Path
function Invoke-NextPython {
    & $PythonExe -B -X utf8 @args
    if ($LASTEXITCODE -ne 0) { throw "Python failed with exit code $LASTEXITCODE" }
}
Invoke-NextPython --version
Invoke-NextPython -m pip install --index-url https://download.pytorch.org/whl/cu128 torch==2.9.0
Invoke-NextPython -m pip install -r next/requirements.txt
Invoke-NextPython -m pip check
Invoke-NextPython next/verify.py --tests
Invoke-NextPython next/test_api.py
Invoke-NextPython next/select_evidence.py next/example.json --max-nodes 50
Invoke-NextPython next/mixed/example.py
```

继续使用同一 PowerShell 会话。无 CUDA 时可省略专用 PyTorch 安装行，按需使用 CPU 版本并将后文的 `--device cuda` 改为 `--device cpu`。原 E5 结果在 RTX 5070 Ti Laptop GPU 上取得。设备、浮点实现、软件版本或同分排序的差异都可能影响向量摘要和后续结果。若比较失败，保留首个不一致之处并核对环境。不要用新输出替换原始参照。

## 3　取得公开原件并复核非训练子项

各下载器先检查本地文件，首次下载所用版本和摘要在各自脚本中。QuAC 和 CoQA 只调用数据读取函数，避免运行会直接改写结果的默认主程序。QASPER 与 SciFact 入口在取数后也执行核算。

```powershell
Invoke-NextPython -c "import sys; sys.path.insert(0, 'next/quac'); import run; run.load_data(offline=False)"
Invoke-NextPython -c "import sys; sys.path.insert(0, 'next/coqa'); import coqa; coqa.retrieve(offline=False)"
Invoke-NextPython next/qasper/run.py --download
Invoke-NextPython next/interval/corpus.py --download
Invoke-NextPython next/verify.py --public references corpus
```

| 公开来源 | 缓存位置和核对依据 |
| --- | --- |
| [QuAC v0.2](https://s3.amazonaws.com/my89public/quac/val_v0.2.json) | `quac/.cache/val_v0.2.json`，由 [run.py](quac/run.py) 验证 |
| [CoQA v1.0](https://nlp.stanford.edu/data/coqa/coqa-dev-v1.0.json) | `coqa/.cache/coqa-dev-v1.0.json`，先尝试 [Stanford 下载地址](https://downloads.cs.stanford.edu/nlp/data/coqa/coqa-dev-v1.0.json)，见 [coqa.py](coqa/coqa.py) |
| [QASPER v0.3](https://qasper-dataset.s3.us-west-2.amazonaws.com/qasper-train-dev-v0.3.tgz) | `qasper/.cache/qasper-train-dev-v0.3.tgz`，检查归档与 dev 成员，见 [run.py](qasper/run.py) |
| [SciFact](https://scifact.s3-us-west-2.amazonaws.com/release/latest/data.tar.gz) | `interval/.cache/scifact.jsonl`，即便 latest 地址变化也须通过 [corpus.py](interval/corpus.py) 中的归档与成员摘要 |
| [MultiDoc2Dial v1.0](https://doc2dial.github.io/multidoc2dial/file/multidoc2dial.zip) | `decision/.cache` 及 `dense/.cache/md2d`，检查压缩包和文档、训练对话、验证对话三份 JSON，见 [retrieve.py](decision/retrieve.py) |
| [intfloat/e5-small-v2 固定修订](https://huggingface.co/intfloat/e5-small-v2/tree/ffb93f3bd4047442299a41ebb6fa998a38507c52) | `dense/.cache/e5-small-v2`，使用 [fetch.py](dense/fetch.py) 对权重检查大小及 SHA-256，对五个较小文件检查大小及 Git blob ID |

旧工作区可能有兼容性的同级缓存。独立解压的 `next` 直接走本包下载入口。下载地址据随包脚本列出，离线复核不会测试服务器可用性。原始语料、向量、逐轮输出和本地树表均留在本地。

### QuAC 与 CoQA 的历史环境

`quac/results.json` 和 `coqa/results.json` 自带 `python=3.14.0` 与 `numpy=2.4.6`。在主环境 3.12.7 / 1.26.4 上，`references` 重新计算两份 JSON，报告上述两个顶层版本字段的变化，只对这两个字段放宽比较。其余字段按 JSON 内容逐一比较，没有数值容差。两组均已按这一口径核对。此例外不扩展到其他脚本、版本字段、输入摘要或置信区间。

要连版本一起复核，请另建仅用于这两项的 CPython 3.14.0 环境，避免在主环境中替换 NumPy。`py -3.14` 可能定位其他补丁版本，先核对 `--version`。下面倒数第三行比较 JSON 内容，末两行使用原实验脚本直接比较序列化文本，可任选一种。

```powershell
py -3.14 -m venv .venv-next-314
$ArchivePython = (Resolve-Path .\.venv-next-314\Scripts\python.exe).Path
& $ArchivePython --version
& $ArchivePython -m pip install numpy==2.4.6
& $ArchivePython -B -X utf8 next/verify.py --public references --strict-runtime
& $ArchivePython -B -X utf8 next/quac/run.py --offline --check
& $ArchivePython -B -X utf8 next/coqa/coqa.py --offline --check
```


## 4　重建 MultiDoc2Dial 的训练缓存

从干净包构建时按顺序运行。首次执行会在各子目录创建 `.cache` 并写入数据或覆盖已有的中间文件。若仅想核对原有缓存，跳到第 5 节。下面的命令保留发布的研究汇总，未使用 `--write`。请注意 QuAC、CoQA、dense 与部分 fusion 脚本需要显式传 `--check` 才会只比较汇总。实验脚本会检查数据摘要与协议，失败时不要跳过校验。

### 4.1　词面候选、联合预测、端点与留域重建

```powershell
Invoke-NextPython next/decision/prepare.py --download
Invoke-NextPython next/decision/fit.py
Invoke-NextPython next/decision/evaluate.py
Invoke-NextPython next/inductive/run.py --jobs 2
Invoke-NextPython next/direct/train_heads.py
Invoke-NextPython next/minimax/study.py
Invoke-NextPython next/verify.py --public decision regret
```

`decision` 负责建立训练和验证数表、拟合并解码。`inductive` 为留域实验重新构造源域输入并拟合。`direct` 拟合直接预测的端点，`minimax` 从既有预测重新生成搜索记录。`regret` 中包括线性规划、整数规划和完整的分支比较，可能耗时较长。内存紧张时可将支持的 `--jobs 2` 改为 `--jobs 1`。

### 4.2　E5、语义与词面融合、严格留域

```powershell
Invoke-NextPython next/dense/fetch.py --download
Invoke-NextPython next/dense/vectors.py --download --device cuda
Invoke-NextPython next/dense/dense_rank.py
Invoke-NextPython next/dense/dense_eval.py --cached-ranks --check
Invoke-NextPython next/dense/audit_dense.py --check
Invoke-NextPython next/fusion/fusion_data.py --device cuda
Invoke-NextPython next/fusion/prepare_fusion.py
Invoke-NextPython next/fusion/fit_fusion.py
Invoke-NextPython next/fusion/decode_fusion.py
Invoke-NextPython next/fusion/evaluate_fusion.py --check
Invoke-NextPython next/fusion_inductive/build_inductive.py --jobs 2
Invoke-NextPython next/fusion_inductive/fit_inductive.py
Invoke-NextPython next/fusion_inductive/evaluate_inductive.py --check
Invoke-NextPython next/use/trees.py
Invoke-NextPython next/verify.py --public fusion mixed
```

`vectors.py` 维护单独的 `dense/.cache/md2d`，首次执行需保留 `--download`，即使在 `decision` 下已有语料。`dense_rank.py` 生成待复核的排名。`fusion_inductive` 同时依赖 4.1 的留域数表和 4.2 的语义矩阵。`use/trees.py` 会重新拟合并导出本地数值树，供接口、证书、跨语料迁移与历史压力测试使用。`mixed` 基于固定语义分数求解与复核随机策略，命中数取策略分布下的期望，不能把小数当成一次实际抽样的命中轮数。

### 4.3　跨语料、历史扰动与去除客服历史后的重训

```powershell
Invoke-NextPython next/fusion_transfer/run_transfer.py --device cuda
Invoke-NextPython next/transfer_audit/check.py
Invoke-NextPython next/history_stress/stress_history.py --device cuda
Invoke-NextPython next/history_train/prepare_blank.py --jobs 2
Invoke-NextPython next/history_train/fit_blank.py
```

第一行会创建 QuAC 与 CoQA 的本地向量文件，后续可复用。`history_stress` 逐步重建历史时还要使用 E5 做推理。`history_train` 在训练阶段去掉客服回答，重新拟合并校验结果，不能只用压力测试的汇总替代。

### 4.4　其他独立实验

这些命令使用前面的环境或缓存，涉及额外拟合、本地推理或设备计时，未包含在 `--public` 中。

```powershell
Invoke-NextPython next/decision_review/refit.py
Invoke-NextPython next/cross_corpus/transfer.py
Invoke-NextPython next/triage/test_ranking.py
Invoke-NextPython next/triage/study.py
Invoke-NextPython next/use/test_search.py --model both --device cuda
Invoke-NextPython next/timing/benchmark.py --check
```

`decision_review/refit.py` 独立复拟合，`cross_corpus/transfer.py` 重建词面迁移模型。`triage/study.py` 用固定的融合预测训练排序诊断模型并执行重复拟合。`timing` 校验程序摘要、数值误差和检查次数，实际耗时需按运行机器单独报告。

## 5　已有缓存时按组重放

```powershell
Invoke-NextPython next/verify.py --public references corpus
Invoke-NextPython next/verify.py --public decision regret
Invoke-NextPython next/verify.py --public fusion mixed
Invoke-NextPython next/verify.py --public transfer history
```

| 组名 | 要先准备的输入 | 组内实际重做的内容 |
| --- | --- | --- |
| `references` | QuAC、CoQA 原件 | 重新生成两份主 JSON 的内容，按第 3 节处理历史版本字段 |
| `corpus` | 第 3 节四份原件 | QuAC 机制测试、主审计与机制实验、CoQA 审计、QASPER 主实验及独立比对、pair 与 interval 核算 |
| `decision` | 4.1 的语料、训练表、预测和解码 | 独立核对数表与验证集、聚类及重复度诊断、稳健端点与直接端点评估 |
| `regret` | 4.1 及 minimax 分支记录 | 真实样本上的独立求解、全量后悔值与两种分支策略比对 |
| `fusion` | 4.1 至 4.2 的完整缓存 | 使用既有 E5 排名与模型分数，复核解码、融合评估、严格留域与证书。`fit_inductive.py --check` 只做复核 |
| `mixed` | `fusion/.cache` 中的四域验证输入、分数与解码 | 逐轮重求随机策略、检查完整轨迹摘要与配对统计 |
| `transfer` | 第 3 节原件、数值树、4.3 中已建立的迁移向量 | 复用向量和树重做语义迁移，再由另一程序核对候选与命中 |
| `history` | 4.1 至 4.2 的完整缓存和 E5 权重 | 固定模型依次推演缺失历史、自反馈与原有历史，核对 `history_stress` 的结果 |

## 6　独立重放 Lean

需要 Lean 4.36.0、`leanchecker` 和已编译的 Mathlib。原工具链对应 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。工具和编译缓存不随研究包分发。若 `lean` 和 `leanchecker` 在 PATH 中，且 `LEAN_PATH` 已指向 Mathlib 与其依赖的编译目录，可直接执行以下命令。

```powershell
Invoke-NextPython next/packing_lean/verify_all.py
Invoke-NextPython next/mixed_lean/verify.py --all
```

也可在任一命令后追加 `--lean-bin "$proofEnv/lean-4.36.0-windows/bin" --mathlib-path "$proofEnv/path.txt"`。此处 `$proofEnv` 是本机工具目录，`path.txt` 仅含一行本机可用的 `LEAN_PATH`。不要将 `--log` 指回发布日志。

第一条在独立临时目录中验证七个模块、236 个去重定理和两项定义，另见 [七模块说明](packing_lean/README.md)。

第二条单独核对[扩展版](mixed_lean/README.md)，其中包含前七个模块和 HiddenDraw 的 62 条新定理，合计 8 个模块、298 个去重定理、两项定义。只想重放随机策略及其依赖时，可去掉第二条的 `--all`。两份日志中的公共定理只计一次。

[五位置示例](boundary_lean/README.md) 的独立形式化核验另行运行 `Invoke-NextPython next/boundary_lean/verify.py`。这一证明与第 1 节的六位置分数证书分开验证。要一次重放含五位置示例的九个模块，可使用 `Invoke-NextPython next/boundary_lean/verify.py --all`。

Lean 的结论只覆盖形式化的命题，Python 实现、模型拟合和经验指标仍需各自的测试。

## 7　本次完整归档与新增试验

本版本全部文件清单为 [MANIFEST.sha256](MANIFEST.sha256)。请在独立解压目录的父层使用第一节的工作目录约定。**只想核验已交付成果时，优先用以下两条命令。**

~~~powershell
python -I -S -B -X utf8 next/verify_all.py
python -B -X utf8 next/verify_all.py --tests
~~~

第一条在不加载 site-packages 的独立解释器中检查文件清单、原验收输出、证明源码与日志、端点和完整段小例、近似算法的独立实现对照、网页嵌入数据、应用统计及校验记录。第二条另外运行科学计算依赖下的测试，包含旧套件、多项线性规划、语料格式和问答统计的合成检查。两条均不重新训练、不下载语料、不启动浏览器、不执行 Lean 编译、不重做模型推理。请勿启用 Python 优化选项，否则断言会失效。

### 7.1　长区间、误差界和大预算算法

~~~powershell
python -I -S -B -X utf8 next/boundary_audit/verify.py
python -I -S -B -X utf8 next/wide/test_wide.py
python -I -S -B -X utf8 next/wide/solve.py --verify next/wide/large_certificates.json
python -B -X utf8 next/band_lp/validate.py
python -B -X utf8 next/scaling_audit/check.py --network
python -I -S -B -X utf8 next/additive/test_scheme.py
python -I -S -B -X utf8 next/additive_audit/check.py
python -I -S -B -X utf8 next/additive_stress/stress.py --medium-only
python -I -S -B -X utf8 next/additive_stress/stress.py
python -I -S -B -X utf8 next/additive/advantage.py
~~~

[双边响应](wide/README.md)和[最小误差投影](band_lp/README.md)均支持单独运行。最后一条仅凭给定的上下界和整数网格即可证明当前策略优于任何固定选择。[难例对照](additive_stress/README.md)的全量命令比完整离线套件的快速子集更久。压力样本为合成数据，硬件计时不计入数学核对。

### 7.2　额外的原生数学重放

第 6 节的 Lean 环境准备好后，运行下列五条即可覆盖主线 17 个不重复模块。第一条含前七个模块和 HiddenDraw。其余模块单独重放。每个程序也接受第 6 节的本机路径参数。

~~~powershell
python -I -S -B -X utf8 next/boundary_lean/verify.py --all
python -I -S -B -X utf8 next/six_lean/verify.py
python -I -S -B -X utf8 next/preserve_lean/verify.py
python -I -S -B -X utf8 next/stability_lean/verify.py
python -I -S -B -X utf8 next/bridge_lean/verify.py
~~~

339 + 77 + 42 + 47 + 49 共 554 条具名定理和辅助引理，另查两项定义。总数不代表独立创新数。形式化范围分别见[六段](six_lean/README.md)、[保留条件](preserve_lean/README.md)、[稳定性路径](stability_lean/README.md)、[投影更新](bridge_lean/README.md)。二分图修正流的存在与分解、取等例和 Python 是否实现相应前提另由书面证明与程序验收覆盖。

### 7.3　InSCIt 两个划分与扩库对照

完整开发集需已有数值树和 E5 本地权重，按 4.2 和 4.3 准备。另一划分上的 BM25 复查无需训练。用于回放的原文和上游候选均只保留在本地隐藏缓存目录，使用者应按照公开来源条件获取。

~~~powershell
python -B -X utf8 next/fresh/source.py --download
python -B -X utf8 next/fresh/lock.py
python -B -X utf8 next/fresh/inputs.py --device cuda
python -B -X utf8 next/fresh/experiment.py
python -B -X utf8 next/fresh/check.py
python -B -X utf8 next/passage/study.py
python -B -X utf8 next/passage/repair_study.py
python -B -X utf8 next/confirm/inputs.py --download
python -B -X utf8 next/confirm/experiment.py
python -B -X utf8 next/confirm/audit.py
python -B -X utf8 next/rolling_confirm/replay.py
python -B -X utf8 next/rolling_confirm/audit.py
python -B -X utf8 next/rolling_confirm/carry.py
~~~

[首问固定库](fresh/README.md)、[事后保护](passage/PRESERVE.md)、[同源不同划分](confirm/README.md)和[扩库](rolling_confirm/README.md)使用不同条件，不相加总。

### 7.4　固定英文阅读器及模型内后悔

先完成 4.3 的两库迁移。首次运行下载固定版本的公开英文模型约 498 MB。后续阅读器只加载本地文件。程序依赖相同的缓存布局，默认使用 CUDA，严格比较时还会核对运行环境。若硬件不同，复验失败需记录差异，不应覆盖发布结果。

~~~powershell
python -I -S -B -X utf8 next/reader/reader_model.py --download
python -B -X utf8 next/reader/compare.py
python -B -X utf8 next/reader_audit/verify.py
python -B -X utf8 next/reader_audit/span_counts.py
python -B -X utf8 next/reader_audit/audit_logits.py
python -B -X utf8 next/reader_risk/pick.py quac
python -B -X utf8 next/reader_risk/pick.py coqa
python -B -X utf8 next/reader_risk/apply.py
python -B -X utf8 next/reader_risk/statistics_qa.py
python -B -X utf8 next/reader_risk_audit/verify_risk.py
python -B -X utf8 next/reader_risk_audit/bounds.py
python -B -X utf8 next/reader_risk_audit/fixed.py
~~~

[阅读器主实验](reader/README.md)和[策略复查](reader_risk/README.md)对每轮先产生全部选择和预测，随后才独立入组评分。原始选择与回答位置均不在归档。详见[逐窗穷举](reader_audit/README.md)和[双边上界与固定分支复算](reader_risk_audit/README.md)。

### 7.5　页面与归档

双击 [index.html](index.html) 即可离线查看。界面的标准库检查已进统一套件。另有浏览器与 Python 接口的完整交叉测试，需本机可用的 Chrome 或 Chromium 及独立安装的 Python Playwright 库。下面最后一个参数指向含 Playwright 的目录，可按本机调整。此项不下载模型。

~~~powershell
python -B -X utf8 next/test_portal.py --browser --api --playwright-path tmp/demo-test
python -I -S -B -X utf8 next/release.py
~~~

第二条只核对清单与文件，不重写。若自行修改后确需制作新的本地归档，在独立副本中另行运行下面的构建命令。它重建清单并写入父层 dist 的同名研究包，然后在临时目录中解压、逐项核对原件与解压件，调用两套离线验收。正式归档不含模型、语料、训练缓存、逐题预测、临时输出或浏览器运行库。

~~~powershell
python -I -S -B -X utf8 next/release.py --build --copy-test --full
~~~
