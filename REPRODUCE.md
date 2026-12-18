# Reproduction guide · 复现指南

Use a fresh checkout and keep the original line endings. The archived inputs and recorded results are checked byte for byte. The three directories remain independent. Commands below start at the repository root unless stated otherwise. For the archived studies, interpret paths relative to the indicated study directory.

## 1. Check the release offline

~~~bash
python -I -S -B -X utf8 verify_release.py
~~~

Only the Python standard library is needed. This checks 446 files under [revision](revision/README.md), 146 under [frontiers](frontiers/README.md) and 409 under [next](next/README.md), including their three manifests. It compares the recorded files with [snapshots.json](snapshots.json). This check permits additional local files and does not authenticate the publisher or re-train models. For the five original ZIPs, download the files below into one folder, then use `python -I -S -B -X utf8 verify_release.py --archives <folder>`.

| Original snapshot | Scope | Working directory after extracting separately |
|---|---|---|
| [Dialogue revision 1](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/dialogue-revision-20261216.zip) | Single-parent dependencies | Extraction root |
| [Dialogue revision 2](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/dialogue-revision-phase2-20261216.zip) | Multiple parents and language probes | Extraction root |
| [Dialogue revision 3](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/dialogue-revision-phase3-20261216.zip) | Cumulative dialogue work including confirmations and audits | Extraction root |
| [Frontiers](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/nlp-frontiers-20261216.zip) | Retrieval, ranking, evaluation and transcripts | Extraction root |
| [Evidence](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/nlp-evidence-20261216.zip) | Endpoint theory, retrieval and reader tests | Parent of next |

## 2. Replay study checks

The release was checked on Windows with CPython 3.12.7. The following commands run local checks, including independent implementations and frozen predictions. They do not rebuild Lean or fetch external inputs. For the scientific Python suites, see [frontiers requirements](frontiers/requirements.txt) and [evidence requirements](next/requirements.txt). The full model environment is considerably larger than the minimal verification environment.

~~~bash
python -B -X utf8 revision/verify_phase3.py --full --independent
python -B -X utf8 frontiers/verify.py
python -I -S -B -X utf8 next/verify_all.py
python -B -X utf8 next/verify_all.py --tests
~~~

- For [dialogue revision](revision/phase3/README.md), start in `revision/` when following the original instructions. The full checks include phase 2. See [the original examples](revision/README.md) for phase 1.
- For [frontiers](frontiers/README.md), start in `frontiers/` for study-local commands. The entry point can also be called from the root as shown above.
- For [budgeted evidence](next/REPRODUCE.md), run the commands from the parent of `next/`, as in this checkout. Section 7 separates the reader, proof and browser checks.
- For the browser-only tests, see the [supplement](supplement/README.md).

## 3. Full replays and limits

Public-data and model replays require additional downloads and compute. Check [source terms](THIRD_PARTY.md), Python and hardware requirements before running them. Numerical differences can occur across model and GPU stacks. Use a separate checkout for reruns that write results. Retain the original protocol locks.

Lean 4.36.0 was used for the captured checks. Some real-number instances additionally need Mathlib. See [revision instructions](revision/phase3/README.md), [ranking proofs](frontiers/proof/README.md) and [evidence instructions](next/REPRODUCE.md). Logs attest to specific formal statements. Python implementations, data quality and real-world effects require separate evidence.

## 中文说明

三个目录均保留各自研究时的原始字节、协议、清单与相对路径。最早两版对话改口研究已经并入第三版，单独的历史包保留当时的说明和文件版本。请分目录解压，避免覆盖。整库校验只需标准库。原始语料下载、模型重放、Lean 重新编译和浏览器测试是可独立选择的步骤。未提供个人账号、原始用户对话、第三方模型权重或本地缓存。
