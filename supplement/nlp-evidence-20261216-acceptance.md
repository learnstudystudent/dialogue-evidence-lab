# 主验收记录 · 对话证据选择

2026 年 12 月 16 日 · 项目内复核 · Python 3.12.7

[下载本次研究包](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/nlp-evidence-20261216.zip)　[校验文件](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/download/v1.0.0/nlp-evidence-20261216.sha256)

**结论**　通过离线交付验收。保留三段临界定理与稳定性结果作为理论主线。原段保护适合要求完整引用的场景。语义增强有两组英文抽取式回答的实测支持。暂停将随机选择作为提高回答质量的默认方案。

## 分开判断四个问题

| 被核查的说法 | 主验收判断 | 解压后的证据入口 |
|---|---|---|
| 先求每对方案的最坏分差，再加权，能求出真正的随机最优策略 | 在单个连续证据块、起止边际给定、所有合法配对可用且本轮抽样不泄露时，普遍保证当且仅当长度上限至多三。四及以上有六位置强反例 | `next/mixed/BOUNDARY.md`、`next/six_lean/README.md` |
| 提升语义检索能改善抽取回答 | 相对词面组模型，固定阅读器的 QuAC、CoQA 严格组 F1 各提升 0.881、2.138 分。相对语义逐句模型未显示显著优势 | `next/reader/README.md` |
| 在原有开销内保住全部完整原段有用 | InSCIt 同源另一划分 1,168 轮中，整套证据 42 到 71，新增 29、丢失 0。相对直接选整段的 69 轮未能确认显著提升。有一轮输出为空 | `next/confirm/README.md` |
| 降低模型内的最坏损失就会提高回答 F1 | 两个语料上的 F1 差值均未通过预定检验。固定与随机求解已对全部 13,837 个非首轮问题另行复核，两个问题需分开报告 | `next/reader_risk_audit/README.md` |

## 核查边界

- 研究包共 409 项，含 408 个受检文件和一份清单。另存压缩包的 SHA-256。两次压缩的字节完全相同。原有其他阶段文件另存。
- 解压至空目录后通过标准库测试与扩展测试。另在含空格及中文的路径独立解压并运行离线浏览器，核对原生 Python 与网页的算法输出，测试结束后复查文件清单。
- 中文稿共 34 页、34 个书签和 66 个链接。内嵌全部使用的字体。外部论文链接的长期可用性取决于相应出版平台。
- 证明阶段在本机用 Lean 核过 17 个模块的 554 项定理及引理声明和两项定义。下列日志仅代表已形式化的命题，论文其余推导、代码和实验仍需各自审阅。解压验收复核证明源文件与记录，未在空目录重新构建 Lean 环境。
- 研究使用公开英文数据，遵循本项目入组规则。不同分析的样本可能重叠，不合并统计。压缩包不含语料、预训练权重或逐题原文。从原始数据重放模型需另备依赖。尚未做正式盲测或真实用户研究，详见包内 next/REPRODUCE.md。

## 文件摘要与实际运行记录

~~~text
b6214e80b0506250bebe58bd5ba703054e56494c77694572d6266204729ac50d  nlp-evidence-20261216.zip
~~~

从解压后包含 next 的父目录执行。第二条需要相应的科学计算依赖。

~~~powershell
python -I -S -B -X utf8 next/verify_all.py
python -B -X utf8 next/verify_all.py --tests
~~~

标准库及扩展脚本的去重通过记录如下。

~~~text
PASS next/boundary_audit/verify.py
PASS next/scaling_audit/check.py
PASS next/wide/test_wide.py
PASS next/wide/solve.py --verify next/wide/large_certificates.json
PASS next/passage/test_preserve.py
PASS next/confirm/test_confirm.py
PASS next/rolling_confirm/test_rolling.py
PASS next/reader/lock.py
PASS next/reader_audit/offline.py
PASS next/reader_risk_audit/offline.py
PASS next/reader_risk_audit/fixed.py --offline
PASS next/additive/test_scheme.py
PASS next/additive_audit/check.py
PASS next/additive_stress/stress.py --medium-only
PASS next/test_portal.py
PASS next/verify.py --tests
PASS next/band_lp/validate.py
PASS next/scaling_audit/check.py --network
PASS next/wide/test_wide.py --compare-three
PASS next/fresh/test_fresh.py
PASS next/passage/test_whole.py
PASS next/additive/test_scheme.py --lp
PASS next/reader_audit/test_reader_audit.py
PASS next/reader_risk_audit/test_risk.py
PASS isolated archive tests
~~~

浏览器与独立压缩复核摘录如下。

~~~text
PASS identical bytes on second compression b6214e80b0506250bebe58bd5ba703054e56494c77694572d6266204729ac50d
PASS independent enumeration: 64 inputs, 450 integer tables, 439 budgets, 23369 feasible choices
PASS native select_evidence.py exact values, ranges and witnesses for 439 budgets
PASS strict paragraph repair vs preserve.py: 28431 legal preset configurations, 128 random records including ties and zero costs
PASS 1190px: 72 paired report views, 16 InSCIt systems, 303 width mixtures, strict paragraph repair, 6 reader and 3 rolling views, example controls, keyboard, invalid inputs, custom JSON export, offline
PASS 790px: 72 paired report views, 16 InSCIt systems, 303 width mixtures, strict paragraph repair, 6 reader and 3 rolling views, example controls, keyboard, invalid inputs, custom JSON export, offline
PASS 390px: 72 paired report views, 16 InSCIt systems, 303 width mixtures, strict paragraph repair, 6 reader and 3 rolling views, example controls, keyboard, invalid inputs, custom JSON export, offline
PASS 320px: 72 paired report views, 16 InSCIt systems, 303 width mixtures, strict paragraph repair, 6 reader and 3 rolling views, example controls, keyboard, invalid inputs, custom JSON export, offline
PASS offline browser on Chinese path and archive integrity after UI checks
~~~

形式化核验共五组，依次为基础与边界、六位置反例、原段保护、路径稳定性和辅助变量误差。

~~~text
PASS modules=9 unique_theorems=339 checked_definitions=2 axiom_reports=341
PASS modules=5 unique_theorems=77 axiom_reports=77
PASS modules=1 unique_theorems=42 axiom_reports=42
PASS modules=1 unique_theorems=47 axiom_reports=47
PASS modules=1 unique_theorems=49 axiom_reports=49
~~~
