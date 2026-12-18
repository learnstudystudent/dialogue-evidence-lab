# Dialogue Evidence Lab

[中文](README.md) · [Research snapshots](https://github.com/learnstudystudent/dialogue-evidence-lab/releases/tag/v1.0.0) · [Reproduction](REPRODUCE.md) · [License](LICENSE)

What must a dialogue system remember after a user changes an instruction? When a reader has a limited context budget, which passages should it receive? This repository collects experiments, proofs, source code, numerical predictions and counterexamples from three related projects. The manuscripts are working drafts. Codex assisted with implementation, writing, experiments and internal cross-checks. External replication and peer review remain open.

**Try a revision.** A reminder for a 15:00 meeting currently reads 14:00. It could be fixed at 14:00 or set one hour before the meeting. Moving the meeting to 17:00 distinguishes these two rules. The example below illustrates when to ask for clarification.

~~~bash
git clone https://github.com/learnstudystudent/dialogue-evidence-lab.git
cd dialogue-evidence-lab
python -I -S -B -X utf8 verify_release.py
python -B -X utf8 revision/dialogue.py
python -I -S -B -X utf8 next/wide/solve.py
~~~

Use Python 3.12. These examples need no model, network access or third-party packages. Most reports and demo controls are in Chinese. After downloading, open [the revision demo](revision/phase3/demo.html), [case explorer](revision/phase3/audit.html), [cross-task results](frontiers/index.html), [three-position example](supplement/endpoint-risk.html) or [evidence playground](next/index.html) in a local browser.

## Reading paths

1. **[Dialogue revision](revision/README.md)** studies dependency representations, clarification and simulated feedback. The guarantees depend on explicit structural assumptions. See the English drafts on [confirmations](revision/output/pdf/confirmations.pdf) and [calibration](revision/output/pdf/calibration.pdf), plus the [direction audit](revision/reports/DIRECTION_AUDIT.md).
2. **[Four experimental studies](frontiers/README.md)** cover [document retrieval](frontiers/dialogue-note.pdf), [grouped evidence](frontiers/evidence-note.pdf), [order-swapped evaluation](frontiers/judging/README.md) and [streaming transcripts](frontiers/streaming/README.md).
3. **[Budgeted evidence selection](next/README.md)** includes a [34-page manuscript](next/output/pdf/evidence-under-budget.pdf), [threshold proof](next/mixed/BOUNDARY.md), [exact solver](next/wide/README.md), [approximation algorithm](next/additive/README.md) and [paragraph repair](next/passage/PRESERVE.md).

## What the evidence supports

With one contiguous evidence block, fixed endpoint marginals, all order- and width-compatible pairings permitted and a hidden draw from a public strategy, maximizing regret separately for every pair of choices is universally exact for randomized optimization iff the maximum block length is at most three. [Six-position constructions](next/six_lean/README.md) show failure at every larger maximum width. This is a model-specific threshold. Formal checks cover selected propositions and auxiliary lemmas.

- On 3,766 [MultiDoc2Dial decisions](next/direct/README.md), exact minimax regret recovered the full evidence 1,779 times. Simple endpoint multiplication recovered it 1,809 times, and direct group prediction 1,817 times.
- Adding semantic retrieval to the lexical group baseline improved answer token F1 with a [fixed extractive reader](next/reader/README.md) by 0.881 on QuAC and 2.138 on a strict CoQA subset. The group model showed no significant advantage over the semantic sentence model. [Randomization](next/reader_risk/README.md) reduced modeled regret without a statistically significant F1 gain over the best fixed policy.
- On a separate [InSCIt split](next/confirm/README.md), repair preserved all 42 existing hits while reaching 71 of 1,168. Direct paragraph selection reached 69. The difference between 71 and 69 was inconclusive.

These results do not establish novelty, deployment benefit, general generative performance or user satisfaction. See [data and model notices](THIRD_PARTY.md) before reusing derivative files, and cite the [release](CITATION.cff) along with the relevant upstream work.
