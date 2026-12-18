"""Rebuild the fixed joint selections, audit review ranking. Offline, no text or model I/O."""
from pathlib import Path
import argparse
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT/"use"))
from ranking import audit, DOMAINS, np
from certify import Endpoints, validated, _pack, objective

PROTOCOL = "95659bd0fa65048821d0a4b30d86f3d3644c875e2127272b29279bedd78cfe32"


def features(w, runs, c, budget):
    """No labels or future information. All non-empty valid candidate groups count."""
    law = Endpoints.from_joint(w, np.r_[runs[1:] == 1, True])
    _, fees, k, b = validated(w, c, 10, budget)
    chosen, val = _pack(w, fees, k, b)
    assert val == objective(w, chosen) and int(c[chosen].sum()) <= budget and chosen.sum() <= 10
    cert = law.regret(chosen, c, 10, budget)
    lo, hi = law.bounds(chosen)
    assert 0 <= lo <= val <= hi <= law.total and law.total > 0
    adj = runs[1:] > 1
    neighbors = np.r_[False, chosen[:-1] & adj] | np.r_[chosen[1:] & adj, False]
    blocked = int((chosen & ~neighbors).sum())
    prob = w[w > 0].astype(float)/law.total
    assert abs(float(prob.sum())-1) < 1e-10
    ent = -np.sum(prob*np.log(prob))
    ng = int(runs.sum())
    assert ng > 1
    z = [val/law.total, float(prob.max()), float(w.max())/(10**9), float(ent),
         ent/np.log(ng), np.log(law.total), np.log(ng), np.log1p(budget),
         int(c[chosen].sum())/max(1, budget), int(chosen.sum()),
         cert.regret/law.total, (hi-lo)/law.total, blocked]
    return chosen, z


def samples():
    cache = ROOT/"fusion"/".cache"
    x, err, domains, ids = [], [], [], []
    for f, domain in enumerate(DOMAINS):
        with np.load(cache/f"validation_{f}_X.npz", allow_pickle=False) as inp:
            grid, meta = inp["grid"], inp["meta"]
        scores = np.load(cache/f"score_X_{f}_g.npy", allow_pickle=False)
        with np.load(cache/f"decoded_X_{f}.npz", allow_pickle=False) as doc:
            hits, count, words = (doc[key][:, 4] for key in ("y", "count", "spend"))
        a = b = 0
        for j, row in enumerate(meta):
            cap, n = map(int, row[6:8])
            u = grid[a:a+n]
            runs, c = u[:, 0], u[:, 1]
            ng = int(runs.sum())
            w = np.zeros((n, 3), dtype=np.int64)
            w[runs[:, None] > np.arange(3)] = scores[b:b+ng]
            chosen, feat = features(w, runs, c, cap)
            x.append(feat)
            # Score only after deciding. Out-of-pool references remain in the denominator.
            ok = int(u[chosen, 2].sum() == row[3])
            assert ok == hits[j] and chosen.sum() == count[j] and c[chosen].sum() == words[j]
            err.append(1-ok)
            ids.append(int(row[0]))
            domains.append(f)
            a += n
            b += ng
        assert a == len(grid) and b == len(scores) and len(meta) == len(hits)
        print("Checked", domain, len(meta), flush=True)
    x, y, d, ids = map(np.asarray, (x, err, domains, ids))
    assert x.shape == (3766, 13) and np.isfinite(x).all()
    assert len(np.unique(ids)) == 661 and y.sum() == 1753
    for subset, expected in [(x[:, 10] == 0, (1541, 555)), (x[:, 10] > .01, (388, 281))]:
        assert (subset.sum(), y[subset].sum()) == expected
    return x, y, d, ids


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="create or replace local aggregate results")
    args = p.parse_args()
    assert sha256((HERE/"PROTOCOL.md").read_bytes().replace(b"\r\n", b"\n")).hexdigest() == PROTOCOL
    results = audit(*samples())
    results["protocol_sha256_lf"] = PROTOCOL
    target = HERE/"results.json"
    if args.write:
        target.write_bytes((json.dumps(results, indent=2, allow_nan=False)+"\n").encode())
    else:
        assert json.loads(target.read_text(encoding="utf8")) == results
    print("PASS checks, joint_rule_supported =", results["meets_joint_rule"],
          results["fixed"]["all"]["comparisons"]["BWIR-BWI"])


if __name__ == "__main__":
    main()
