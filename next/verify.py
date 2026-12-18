"""Check the next/ release offline. Optional local replays require prebuilt caches."""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
N = 3766
CAP = "cap_F_words"


def expect(value, expected, label):
    if value != expected:
        raise ValueError(f"{label}: got {value!r}, expected {expected!r}")


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def record(key):
    return json.loads((ROOT / f"{key}.json").read_bytes())


def check_lean_logs():
    """Use the same declaration inventory and axiom policy as a fresh replay."""
    lean = runpy.run_path(str(ROOT / "packing_lean/verify_all.py"))
    unified = (ROOT / "packing_lean/verified_all.txt").read_text("utf8").splitlines()
    version = unified[0]
    expect(version.startswith("Lean (version 4.36.0,"), True, "Lean version")
    summary = [version]
    reports = {}
    dependencies = {"Packing": "IsolatedGain", "PathBudget": "VisibleRoof"}
    theorem_names, definition_names = set(), set()
    for folder, module, count, checksum in lean["MODULES"]:
        path = ROOT / f"{folder}_lean" / f"{module}.lean"
        expect(digest(path), checksum, path.name)
        names, defs = lean["declared"](module, lean["snapshot"](path), count)
        theorem_names.update(names)
        definition_names.update(defs)
        reports[module] = (checksum, names | defs)
        summary.extend((f"{module}.lean sha256_lf={checksum}", f"replaying {module}",
                        f"PASS {module} theorems={count} definitions={len(defs)}"))
        lines = (path.parent / "verified.txt").read_text("utf8").splitlines()
        expect(lines[0], version, module)
        start = 1
        dependency = dependencies.get(module)
        order = [dependency, module] if dependency else [module]
        for name in order:
            sha, declarations = reports[name]
            expect(lines[start], f"{name}.lean sha256={sha}", name)
            end = start + 1 + len(declarations)
            lean["check_axioms"]("\n".join(lines[start + 1:end]), declarations)
            expect(lines[end], f"replaying {name}", name)
            start = end + 1
        local = len(reports[module][1])
        inherited = len(reports[dependency][1]) if dependency else 0
        last = f"PASS modules={len(order)} axiom_reports={inherited+local}"
        if dependency:
            last += f" dependency={inherited} local={local}"
        expect(lines[start:], [last], module)
    expect((len(reports), len(theorem_names), len(definition_names)), (7, 236, 2), "Lean inventory")
    summary.append("PASS modules=7 unique_theorems=236 checked_definitions=2 axiom_reports=238")
    expect(unified, summary, "unified log")
    print("PASS Lean sources and saved logs: 7 LF hashes, 236 theorems, 2 definitions; no recompilation")

    # The eighth module has its own checker. Its --all transcript repeats the
    # original seven modules once, then records all HiddenDraw axiom reports.
    mixed = runpy.run_path(str(ROOT / "mixed_lean/verify.py"))
    expect(mixed["MODULES"][:-1], lean["MODULES"], "unchanged first seven modules")
    folder, module, count, checksum = mixed["MODULES"][-1]
    expect((folder, module, count), ("mixed", "HiddenDraw", 62), "eighth module")
    path = ROOT / "mixed_lean/HiddenDraw.lean"
    expect(digest(path), checksum, path.name)
    extra_names, extra_defs = lean["declared"](module, lean["snapshot"](path), count)
    expect((len(extra_names | theorem_names), len(extra_defs)), (298, 0), "combined Lean inventory")
    lines = (path.parent / "verified.txt").read_text("utf8").splitlines()
    header = summary[:-1] + [f"{module}.lean sha256_lf={checksum}", f"replaying {module}"]
    expect(lines[:len(header)], header, "extended replay")
    lean["check_axioms"]("\n".join(lines[len(header):-2]), extra_names)
    expect(lines[-2:], ["PASS HiddenDraw theorems=62 definitions=0",
                        "PASS modules=8 unique_theorems=298 checked_definitions=2 axiom_reports=300"],
           "extended summary")
    print("PASS HiddenDraw LF hash and 62 additional saved reports: 298 theorems + 2 definitions in total")


def check_sources():
    # Check source fingerprints embedded in the studies. Windows JSON paths use backslashes.
    paths = sorted(ROOT.glob("*/*.py")) + sorted(ROOT.glob("*.py"))
    for path in paths:
        compile(path.read_bytes(), path.name, "exec")
    checks = []
    for folder in ("quac", "coqa", "quac_mechanism", "qasper", "dense", "fusion",
                   "fusion_inductive", "history_stress", "triage"):
        d = record(folder + "/results")
        key, = [k for k in d if k.startswith("protocol")]
        checks.append((ROOT / folder / "PROTOCOL.md", d[key]))
    for folder, key in [("dense", "script_sha256_lf"), ("fusion", "code_sha256_lf"),
                        ("fusion_inductive", "program_sha256_lf")]:
        for file, value in record(folder + "/results")[key].items():
            base = ROOT if folder == "fusion" else ROOT / folder
            checks.append((base / file.replace("\\", "/"), value))
    for source, key, file in [
        ("quac/results", "script_sha256_lf", "quac/run.py"),
        ("quac/audit", "main_json_sha256_lf", "quac/results.json"),
        ("quac/audit", "audit_script_sha256_lf", "quac/audit.py"),
        ("quac_mechanism/results", "previous_results_sha256_lf", "quac/results.json"),
        ("quac_mechanism/results", "previous_audit_sha256_lf", "quac/audit.json"),
        ("coqa/results", "main_sha256_lf", "coqa/coqa.py"),
        ("coqa/results", "bm25_sha256_lf", "quac/run.py"),
        ("coqa/results", "lookup_sha256_lf", "quac_mechanism/mechanism.py"),
        ("coqa/audit", "audit_sha256_lf", "coqa/coqa_audit.py"),
        ("coqa/audit", "dependencies_sha256_lf", "quac/audit.py"),
        ("dense/results", "retrieval_sha256_lf", "decision/retrieve.py"),
        ("dense/audit", "main_sha256_lf", "dense/results.json"),
        ("dense/audit", "decision_sha256_lf", "decision/results.json"),
        ("dense/audit", "audit_sha256_lf", "dense/audit_dense.py"),
        ("coqa/audit", "main_results_sha256_lf", "coqa/results.json"),
        ("quac_mechanism/results", "script_sha256_lf", "quac_mechanism/mechanism.py"),
        ("fusion/results", "original_result_sha256_lf", "decision/results.json"),
        ("fusion_inductive/results", "strict_baseline_sha256_lf", "inductive/results.json"),
        ("fusion_inductive/results", "validation_source_sha256_lf", "fusion/results.json"),
    ]:
        checks.append((ROOT / file, record(source)[key]))
    for file, value in record("timing/results")["input_sha256_lf"].items():
        folder = {"endpoints.py": "robust", "packing.py": "decision"}.get(file, "timing")
        checks.append((ROOT / folder / file, value))
    for path, expected in checks:
        expect(digest(path), expected, path.name)
    print(f"PASS Python syntax and {len(checks)} recorded protocol, code and result hashes")


def check_combinatorics():
    code = runpy.run_path(str(ROOT / "interval/codec.py"))["Code"]([1, 1, 1], k=2)
    expect(code.count, 13, "interval alphabet")
    for i in range(code.count):
        expect(code.encode(code.witness(i)), i, "round trip")
    for groups, tag in [([{0, 1}, {1, 2}], "0"), ([{0, 2}, {1}], "1")]:
        bits = code.pack(groups)
        expect(bits[0], tag, "encoding branch")
        expect(set(code.unpack(bits)), set(map(frozenset, groups)), "decoded groups")
    robust, exact = record("robust/verified"), record("minimax/verified")
    expect((robust["all_pairs"], robust["regret_cases"]), (1753200, 14742), "robust counts")
    expect((exact["cases"], exact["random_cases"]), (7119, 400), "minimax counts")
    for key in ("tables", "fibers"):
        expect(exact[key], robust[key], key)
    obs = record("pair/observations")
    interval = record("interval/results")
    for key in ("mixed", "strict"):
        expect(obs[key]["all"]["minimal_full"]["questions"],
               interval["questions"]["qasper_" + key], key)
    expect(interval["questions"], {"qasper_mixed": 354, "qasper_strict": 267,
                                    "quac": 4935, "scifact": 209}, "corpus counts")
    print("PASS interval toy round trips and fallback; saved enumeration and corpus counts agree")


def check_fusion():
    baseline = record("decision/results")
    strict = record("inductive/results")
    for key, source in (("held_out", baseline["held_out"]), ("inductive", strict)):
        m = record("minimax/" + key)
        expect((m["n"], m["closed"]), (N, N), key)
        expect(m["rules"]["joint"]["hits"], source[CAP]["hits"]["D"], key)
    expect(record("robust/results")[CAP]["rules"]["D"]["hits"], baseline["held_out"][CAP]["hits"]["D"], "robust")
    expect(record("direct/results")["hits"]["D"], baseline["pooled"][CAP]["hits"]["D"], "direct")
    review = record("robust_review/partition_all")
    expect(sum(review[k] for k in ("fewer_nodes", "more_nodes", "no_change")), N, "node comparisons")
    expect((review["matches"], review["original"]["total"], review["disjoint"]["total"],
            review["more_nodes"]), (N, 24296, 9023, 18), "partition totals")
    print("PASS saved minimax and partition summaries: 3766 matches, nodes 24296 -> 9023, 18 increases")

    for folder, source, pair in (("fusion", baseline["pooled"], (1817, 2013)),
                                 ("fusion_inductive", strict, (1767, 1968))):
        for key in ("ten", CAP):
            row = record(folder + "/results")[key]
            metrics = row["metrics"]
            expect(source[key]["n"], N, key)
            for arm in "DIMG":
                expect(metrics["O." + arm]["complete"], source[key]["hits"][arm], folder)
            for name, item in metrics.items():
                expect(item["complete_pct"], round(100 * item["complete"] / N, 6), name)
            for name, item in row["contrasts"].items():
                lhs, rhs = name.split("_vs_")
                net = metrics[lhs]["complete"] - metrics[rhs]["complete"]
                expect((item["net"], item["win"] - item["loss"]), (net, net), name)
                expect(item["difference_pp"], round(100 * net / N, 6), name)
            if key == CAP:
                expect(tuple(metrics[t]["complete"] for t in ("O.D", "X.D")), pair, folder)
                print(f"PASS saved {folder} capped full hits: {pair[0]} -> {pair[1]} of {N}")


def check_transfer():
    for corpus, expected in (("quac", (4935, 1197, 993, 1054)), ("coqa", (7418, 2588, 1910, 2066))):
        source = record(corpus + "/results")
        expect((source["python"], source["numpy"]), ("3.14.0", "2.4.6"), corpus + " archived runtime")
        selection = source["punctuation"]["selection"]
        lexical = record("cross_corpus/" + corpus)
        transfer = record("fusion_transfer/" + corpus)
        audit = record("transfer_audit/" + corpus)
        expect(selection["included" if corpus == "quac" else "broad"], expected[0], corpus)
        for group, n in zip(("all", "strict"), expected[:2]):
            a, b, c = lexical[group], transfer[group], audit[group]
            expect((a["n"], b["n"], c["n"]), (n, n, n), corpus)
            expect((a["dialogs"], b["dialogs"]), (c["dialogues"],) * 2, corpus)
            expect(b["in_pool"], c["contains_group"], corpus)
            for key in ("ten", CAP):
                hits = b[key]["hits"]
                expect({k: c[key]["hits"][k] for k in hits}, hits, f"{corpus} {group} {key}")
                expect(a[key]["hits"]["F"], hits["F"], corpus)
        hits = transfer["strict"][CAP]["hits"]
        expect((hits["O.D"], hits["X.D"]), expected[2:], corpus)
        print(f"PASS saved {corpus} transfer vs audit: n={expected[0]}, strict={expected[1]}, "
              f"strict capped hits {expected[2]} -> {expected[3]}")


def check_history_and_triage():
    history = record("history_stress/results")["by_budget"]
    training = record("history_train/results")["by_budget"]
    for cap, groups in history.items():
        for group, row in groups.items():
            if cap in training:
                fit = training[cap][group]
                for k in ("hits", "segments", "words"):
                    for arm in ("O", "X"):
                        expect(fit[k]["old." + arm], row[k]["blank." + arm], f"{cap}/{group}/{k}")
        for pieces in (("same_doc", "switched"), ("dmv", "ssa", "studentaid", "va")):
            for key, value in groups["all"]["hits"].items():
                expect(sum(groups[p]["hits"][key] for p in pieces), value, "history breakdown")
    shared = history["shared_blank_F"]["all"]["hits"]
    expect((shared["blank.X"], shared["self.X"], shared["recorded.X"]), (1496, 1590, 1987), "history")
    fit = training["shared_blank_F"]["all"]["hits"]
    expect((fit["new.O"], fit["new.X"]), (1375, 1605), "blank training")
    expect(history["own_F"]["all"]["hits"]["recorded.X"],
           record("fusion/results")[CAP]["metrics"]["X.D"]["complete"], "recorded history")
    print("PASS saved history summaries: shared cap X 1496/1590/1987, blank retrain X 1496 -> 1605")

    cert = record("use/certificate")
    triage = record("triage/results")
    study = triage["fixed"]["all"]
    expect((cert["n"], study["n"], study["failures"]), (N, N, N - cert["hits"]["joint"]), "failures")
    zero = cert["zero_regret"]
    expect((cert["hits"]["joint"], cert["hits"]["minimax"], zero["n"] - zero["joint_hits"]),
           (2013, 2011, 555), "certificate")
    queue = [round(study["methods"][key]["precision10"]["value"] * study["budget10"])
             for key in ("low_selected_share", "high_regret")]
    expect((study["budget10"], queue, triage["meets_joint_rule"]), (376, [332, 273], False), "triage")
    print("PASS saved triage: 555 misses at zero regret, top 376 recover 332 vs 273, joint rule false")


def check_mixed():
    data, cert = record("mixed/results"), record("use/certificate")
    expect(digest(ROOT / "mixed/results.json"),
           "eea8d9982bb002017da5c0aa8c0d754525dfd2825c6747f3428ba2c58c639736", "mixed results")
    expect((data["n"], data["closed"]), (N, N), "mixed closure")
    regret = data["regret"]
    expect(sum(regret[k] for k in ("strictly_reduced", "zero", "positive_equal")), N, "mixed partition")
    expect(regret["zero"], cert["zero_regret"]["n"], "mixed zero")
    for key in ("support", "opponent_support"):
        expect(sum(data[key].values()), N, key)
    expect(round(regret["deterministic"]["mean"], 9), cert["exact_regret"]["mean"], "mixed baseline")
    hits = data["hits"]
    for target, key in (("joint", "joint"), ("deterministic", "minimax")):
        expect(hits[target], cert["hits"][key], target)
        comparison = data["comparison_to_" + target]
        expect(comparison["pp"], round((hits["mixed_expected"] - hits[target]) * 100 / N, 7), target)
        low, high = comparison["ci_dialog"]
        expect(low < 0 < high, True, "mixed hit difference interval")
    print("PASS saved mixed summary: 2215 strict regret reductions, expected hits 2009.01199197 of 3766")


def check_retrieval():
    qasper = record("qasper/results")["cohorts"]["strict"]["primary_bootstrap"]
    expect((qasper["n_questions"], qasper["n_papers"], qasper["F_minus_W_pp"]), (267, 163, 0.0), "QASPER")
    quac = record("quac/results")["punctuation"]["subsets"]["all"]
    coqa = record("coqa/results")["punctuation"]["subsets"]["strict"]
    for row, prefix, label, suffix, n, delta in (
            (quac["B"], "", "F_minus_W", "", quac["n"], 204),
            (coqa, "B.", "B.F_vs_B.W", "_turns", coqa["n"], 26)):
        effect = row["contrasts"][label]
        left, right = (row["metrics"][prefix + t]["complete"] for t in ("F", "W"))
        expect(left - right, delta, label)
        expect(effect["win" + suffix] - effect["loss" + suffix], delta, label)
        expect(effect["net"], delta, label)
        expect(effect["difference_pp"], round(delta * 100 / n, 6), label)
    dense = record("dense/results")
    expect(dense["selection"]["included"], N, "dense retrieval")
    for key in ("ten", CAP):
        expect(dense[key]["metrics"]["BM.B.F3"]["complete"],
               record("decision/results")["pooled"][key]["hits"]["F"], key)
    timing = record("timing/results")
    expect(max(timing["max_abs_errors"].values()) <= timing["tolerance"], True, "saved timing errors")
    print("PASS saved retrieval counts, contrasts, dense baseline and numerical error tolerance")


def check_boundary():
    """Execute both primal and dual rational certificates, not archived summaries."""
    check = runpy.run_path(str(ROOT / "mixed/boundary.py"))["check"]
    pairs = (("5/6", "6/7"), ("2/3", "3/4"), ("4/5", "5/6"))
    for width, (actual, surrogate) in enumerate(pairs, start=4):
        row = check(width)
        expect((row["width"], row["actual"], row["surrogate"]),
               (width, actual, surrogate), f"width {width} rational certificates")
    print("PASS six-position exact certificates, actual vs surrogate: h=4 5/6 < 6/7, h=5 2/3 < 3/4, h=6 4/5 < 5/6")


# These subprocesses are kept separate because several studies use modules with
# the same name. Commands here are fixed read/check modes, never --write.
TESTS = (
    "test_api.py", "mixed/test_mixed.py", "decision/test_packing.py", "direct/test_repair.py", "quac/test_quac.py",
    "history_train/test_blank.py", "coqa/test_coqa.py", "qasper/run.py --test-only",
    "dense/test_dense.py", "fusion/test_fusion.py", "history_stress/test_history.py",
    "interval/check.py", "count_check/verify.py", "pair/check.py",
    "robust/test_endpoints.py", "minimax/test_minimax.py", "robust_review/test_disjoint.py",
    "robust_review/check.py", "robust_review/tight.py",
)
PUBLIC = {
    "references": ("quac/run.py", "coqa/coqa.py"),
    "corpus": ("quac_mechanism/test_mechanism.py", "quac/audit.py --check", "quac_mechanism/mechanism.py --offline --check",
               "coqa/coqa_audit.py --check", "qasper/run.py", "qasper/replicate.py",
               "pair/evaluate.py", "interval/corpus.py"),
    "decision": ("decision_review/data_check.py", "decision_review/verify.py",
                 "decision_review/stress.py", "robust/experiment.py", "direct/study.py"),
    "regret": ("robust_review/actual.py", "robust_review/full_regret.py",
               "robust_review/partition.py", "robust_review/partition_all.py"),
    "fusion": ("dense/dense_eval.py --cached-ranks --check", "dense/audit_dense.py --check",
               "fusion/decode_fusion.py --check", "fusion/evaluate_fusion.py --check",
               "fusion_inductive/fit_inductive.py --check",
               "fusion_inductive/evaluate_inductive.py --check",
               "fusion_inductive/test_inductive.py", "use/certify.py"),
    "transfer": ("fusion_transfer/run_transfer.py", "transfer_audit/check.py"),
    "history": ("history_stress/stress_history.py",),
    "mixed": ("mixed/experiment.py",),
}


def compare_reference(path, strict):
    # The archival CLIs include machine versions in their byte comparisons.
    fn = "run" if path.stem == "run" else "study"
    new = getattr(importlib.import_module(path.stem), fn)(True)
    old = json.loads(path.with_name("results.json").read_bytes())
    for key in ("python", "numpy"):
        if old[key] != new[key]:
            print(f"{path.parent.name}: {key} archived={old[key]} current={new[key]}", flush=True)
        if not strict:
            old.pop(key)
            new.pop(key)
    canonical = lambda d: json.dumps(d, sort_keys=True, allow_nan=False)
    if canonical(old) != canonical(new):
        keys = sorted(k for k in old.keys() | new.keys()
                      if k not in old or k not in new or canonical(old[k]) != canonical(new[k]))
        raise ValueError(f"{path.parent.name}: differing fields {keys}")
    print("PASS all JSON fields" if strict else "PASS all JSON fields except python and numpy metadata")


def protect(event, args):
    """Catch accidental network use and writes to inputs by the replay scripts."""
    if event in ("socket.connect", "socket.getaddrinfo", "urllib.Request"):
        raise RuntimeError("Downloads disabled. See REPRODUCE.md for cache preparation.")
    if event == "open":
        if not args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC | os.O_APPEND):
            return
        paths = args[:1]
    elif event in ("os.remove", "os.rename", "os.rmdir"):
        paths = args[:2] if event == "os.rename" else args[:1]
    else:
        return
    for name in paths:
        if isinstance(name, (bytes, str)) and Path(os.fsdecode(name)).resolve().is_relative_to(ROOT):
            raise PermissionError(f"Read-only replay blocked a write to {name}")


def worker():
    command, strict = sys.argv[1:]
    script, *args = command.split()
    path = ROOT / script
    sys.path[0] = str(path.parent)
    sys.argv[:] = [str(path), *args]
    sys.addaudithook(protect)
    if command in PUBLIC["references"]:
        compare_reference(path, strict == "True")
    else:
        runpy.run_path(str(path), run_name="__main__")


def main():
    import tempfile
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tests", action="store_true", help="run longer synthetic checks; requires dependencies")
    parser.add_argument("--public", nargs="*", metavar="GROUP",
                        help="replay local caches, all groups or a subset: " + ", ".join(PUBLIC))
    parser.add_argument("--strict-runtime", action="store_true",
                        help="require Python/NumPy metadata to match too in the references group")
    options = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Run with assertions enabled. Remove PYTHONOPTIMIZE and -O.")
    groups = [] if options.public is None else (options.public or list(PUBLIC))
    for key in groups:
        if key not in PUBLIC:
            parser.error(f"unknown group {key!r}; choose from {', '.join(PUBLIC)}")
    if options.strict_runtime and "references" not in groups:
        parser.error("--strict-runtime requires --public references")
    check_sources()
    check_lean_logs()
    check_combinatorics()
    check_retrieval()
    check_fusion()
    check_transfer()
    check_history_and_triage()
    check_mixed()
    check_boundary()
    print("PASS offline checks only. No training, corpus replay, CI resampling or Lean build in this step.",
          flush=True)
    jobs = (list(TESTS) if options.tests else []) + [j for group in groups for j in PUBLIC[group]]
    if not jobs:
        return
    with tempfile.TemporaryDirectory(prefix="next-check-") as scratch:
        env = dict(os.environ, NUMBA_CACHE_DIR=scratch, HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1")
        for index, cmd in enumerate(jobs, 1):
            print(f"[{index}/{len(jobs)}] {cmd}", flush=True)
            subprocess.run([sys.executable, "-B", "-X", "utf8", "-c",
                            "import runpy; runpy.run_path('verify.py')['worker']()", cmd, str(options.strict_runtime)],
                           cwd=ROOT, env=env, check=True)
    print(f"PASS {len(jobs)} selected replay commands. Training and Lean builds remain separate.")


if __name__ == "__main__":
    main()
