"""Offline review-queue metrics, group resampling, and frozen cross-fitted comparators."""
import os
for name in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from numba import njit
from sklearn.linear_model import LogisticRegression
from threadpoolctl import threadpool_limits

SEED = 20261216
DOMAINS = ("dmv", "ssa", "studentaid", "va")
SIMPLE = ("low_selected_share", "low_top_share", "low_top_raw", "high_entropy", "high_regret")
MODELS = {
    "B": tuple(range(10)),
    "BR": tuple(range(11)),
    "BWI": tuple(range(10)) + (11, 12),
    "BWIR": tuple(range(13)),
}
METHODS = SIMPLE + tuple(MODELS)
PAIRS = (
    ("BWIR", "B"), ("BWIR", "BWI"), ("BR", "B"), ("BWI", "B"),
    ("high_regret", "low_selected_share"), ("high_regret", "low_top_share"),
    ("high_regret", "low_top_raw"), ("high_regret", "high_entropy"),
    ("high_regret", "B"),
)


def predictors(x, y, domain, weight=None):
    """The labels of the held domain never enter the fold's fit or normalization."""
    output = np.full((len(x), len(MODELS)), np.nan)
    if weight is None:
        weight = np.ones(len(x), dtype=np.float64)
    for f in range(4):
        valid = domain == f
        train = (~valid) & (weight > 0)
        fit_x = x[train]
        w = weight[train].astype(np.float64)
        mu = np.average(fit_x, axis=0, weights=w)
        sd = np.sqrt(np.average((fit_x-mu)**2, axis=0, weights=w))
        sd[np.ptp(fit_x, axis=0) == 0] = 1
        assert (sd > 0).all() and len(np.unique(y[train])) == 2
        u, v = (fit_x-mu)/sd, (x[valid]-mu)/sd
        for i, cols in enumerate(MODELS.values()):
            model = LogisticRegression(C=1.0, solver="lbfgs", penalty="l2", fit_intercept=True,
                                       tol=1e-10, max_iter=1000, random_state=SEED)
            model.fit(u[:, cols], y[train], sample_weight=w)
            assert int(model.n_iter_[0]) < 1000
            output[valid, i] = model.decision_function(v[:, cols])
    assert np.isfinite(output).all()
    return output


def risk_scores(x, y, domain):
    singles = np.column_stack((-x[:, 0], -x[:, 1], -x[:, 2], x[:, 3], x[:, 10]))
    return np.column_stack((singles, predictors(x, y, domain)))


def draws(domain, ids, reps):
    """Resample the same number of whole conversations within each domain."""
    groups, g = np.unique(ids, return_inverse=True)
    rep = np.zeros((reps + 1, len(groups)), dtype=np.int32)
    rep[0, :] = 1
    rng = np.random.default_rng(SEED)
    found = set()
    for f in range(4):
        ix = np.unique(g[domain == f])
        assert not found.intersection(ix)
        found.update(ix)
        a = rng.integers(0, len(ix), size=(reps, len(ix)))
        np.add.at(rep[1:], (np.arange(reps)[:, None], ix[a]), 1)
        assert np.all(rep[:, ix].sum(axis=1) == len(ix))
    assert len(found) == len(groups)
    return g, rep


@njit
def _metrics(out, pos, risk, keys, y, g, freq):
    """Columns: AUROC, failed fraction in first 10%, first 20%, and both counts."""
    n = len(keys)
    for rep in range(len(freq)):
        sample_size = failures = 0
        for j in range(n):
            count = freq[rep, g[j]]
            sample_size += count
            failures += count*y[j]
        assert 0 < failures < sample_size
        q10, q20 = sample_size//10, sample_size//5
        assert q10 > 0
        numerator = 0.0
        seen = high_pos = wins = losses = h10 = h20 = 0
        for j in range(n):
            i = keys[j]
            w = freq[rep, g[i]]
            if y[i]:
                wins += w
                h10 += min(w, max(0, q10-seen))
                h20 += min(w, max(0, q20-seen))
            else:
                losses += w
            seen += w
            if j+1 == n or risk[i] != risk[keys[j+1]]:
                numerator += losses*(high_pos+0.5*wins)
                high_pos += wins
                wins = losses = 0
        assert high_pos == failures and seen == sample_size
        out[rep, pos, 0] = numerator/(failures*(sample_size-failures))
        out[rep, pos, 1] = h10/q10
        out[rep, pos, 2] = h20/q20
        out[rep, pos, 3] = h10
        out[rep, pos, 4] = h20


def metrics(pred, y, g, freq, tie):
    """Use half ties for AUROC. The seed-derived tie rank is independent of the score."""
    assert pred.shape[0] == len(y) == len(g) == len(tie)
    out = np.zeros((len(freq), pred.shape[1], 5), dtype=float)
    for i in range(pred.shape[1]):
        risk = np.ascontiguousarray(pred[:, i])
        keys = np.lexsort((tie, -risk))
        _metrics(out, i, risk, keys, y, g, freq)
    return out


def summary(measures, y, names, pairs):
    assert np.isfinite(measures).all()
    score = {}
    labels = ("auc", "precision10", "precision20")
    for t, name in enumerate(names):
        point = measures[0, t]
        ci = np.quantile(measures[1:, t, :3], [.025, .975], axis=0).T
        score[name] = {k: {"value": round(float(point[j]), 8), "ci": ci[j].round(8).tolist()}
                       for j, k in enumerate(labels)}
        score[name].update(captured10=int(point[3]), captured20=int(point[4]),
                           recall10=round(point[3]/int(y.sum()), 8),
                           recall20=round(point[4]/int(y.sum()), 8))
    comparisons = {}
    for a, b in pairs:
        contrasts = measures[:, names.index(a)] - measures[:, names.index(b)]
        bounds = np.quantile(contrasts[1:, :3], [.025, .975], axis=0).T
        rec = {k: {"difference": round(float(contrasts[0, j]), 8),
                   "ci": bounds[j].round(8).tolist()} for j, k in enumerate(labels)}
        rec.update(captured10=int(contrasts[0, 3]), captured20=int(contrasts[0, 4]))
        comparisons[f"{a}-{b}"] = rec
    return dict(n=len(y), failures=int(y.sum()), budget10=len(y)//10,
                budget20=len(y)//5, methods=score, comparisons=comparisons)


def audit(x, y, domain, ids, reps=10000, refits=1000):
    assert 0 < refits <= reps and len(x) == len(y) == len(domain) == len(ids)
    tie = np.random.default_rng(SEED).permutation(len(y))
    g, freq = draws(domain, ids, reps)
    with threadpool_limits(limits=1):
        pred = risk_scores(x, y, domain)
        groups = {}
        for f, name in enumerate(("all",)+DOMAINS):
            sel = np.ones(len(y), dtype=bool) if not f else domain == f-1
            stats = metrics(pred[sel], y[sel], g[sel], freq, tie[sel])
            groups[name] = summary(stats, y[sel], METHODS, PAIRS)
            groups[name]["dialogs"] = len(np.unique(ids[sel]))
        print("Frozen comparisons", groups["all"]["comparisons"]["BWIR-B"], flush=True)
        # Estimation noise in the lightweight review model only. Same cluster draws.
        check = np.zeros((refits+1, len(MODELS), 5), dtype=float)
        for j in range(refits+1):
            p = predictors(x, y, domain, freq[j, g])
            check[j] = metrics(p, y, g, freq[j:j+1], tie)[0]
            if j % 250 == 0:
                print("Review refits", j, flush=True)
        repeat = summary(check, y, tuple(MODELS), PAIRS[:4])
        for m in MODELS:
            assert repeat["methods"][m]["auc"]["value"] == groups["all"]["methods"][m]["auc"]["value"]
        pass_rule = all(groups["all"]["comparisons"][pair][metric]["ci"][0] > 0
                        for pair in ("BWIR-B", "BWIR-BWI") for metric in ("auc", "precision10"))
        return dict(seed=SEED, resamples=reps, refit_repetitions=refits,
                    fixed=groups, refit=repeat, meets_joint_rule=pass_rule)
