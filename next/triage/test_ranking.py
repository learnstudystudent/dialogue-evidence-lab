"""Synthetic-only checks for half ties, grouped queues, and target-domain exclusion."""
from ranking import SEED, draws, metrics, predictors, np, threadpool_limits
from sklearn.metrics import roc_auc_score


def checks():
    rng = np.random.default_rng(SEED)
    lens = rng.integers(4, 11, 32)
    g = np.repeat(np.arange(32), lens)
    d = g//8
    a, freq = draws(d, g+101, 100)
    assert np.array_equal(a, g) and freq[0].sum() == 32
    assert np.all(freq.sum(axis=1) == 32)
    for j in range(4):
        assert np.all(freq[:, j*8:j*8+8].sum(axis=1) == 8)
    n = len(g)
    tie = rng.permutation(n)
    y = np.arange(n, dtype=np.int64) % 2
    risks = np.column_stack((np.ones(n), y, -y, rng.integers(0, 5, n), rng.random(n)))
    m = metrics(risks, y, a, freq, tie)
    assert np.all(m[:, 0, 0] == .5) and np.all(m[:, 1, 0] == 1) and np.all(m[:, 2, 0] == 0)
    for b in range(len(freq)):
        replicas = np.repeat(np.arange(n), freq[b, a])
        for j, col in enumerate(risks.T):
            v = roc_auc_score(y[replicas], col[replicas])
            assert abs(m[b, j, 0]-v) < 1e-12
            ranked = sorted(replicas, key=lambda i:(-col[i], tie[i]))
            for q, f in enumerate((10, 5)):
                k = len(replicas)//f
                observed = int(y[ranked[:k]].sum())
                assert observed == m[b, j, 3+q] and abs(m[b, j, q+1]-observed/k) < 1e-15
    x = rng.normal(size=(n, 13))
    x[:, 3] = 4
    p = predictors(x, y, d)
    for j in range(4):
        flipped = y.copy()
        flipped[d == j] = 1-flipped[d == j]
        preds = predictors(x, flipped, d)
        assert np.array_equal(p[d == j], preds[d == j])
    # Weighted fits must agree with explicitly duplicating conversations.
    w = freq[1, a]
    ii = np.repeat(np.arange(n), w)
    tiled = predictors(x[ii], y[ii], d[ii])
    weighted = predictors(x, y, d, w)
    assert np.allclose(tiled, weighted[ii], rtol=1e-6, atol=1e-7)
    # Omitting a feature must not change models that never consume it.
    x[:, 10] = rng.normal(size=n)
    control = predictors(x, y, d)
    assert np.allclose(p[:, [0, 2]], control[:, [0, 2]], rtol=1e-7, atol=1e-8)
    assert not np.allclose(p[:, 1], control[:, 1])
    print("PASS 505 weighted AUROCs and 1010 queue counts, 4 target-domain label flips, weighting and column exclusion")


if __name__ == "__main__":
    with threadpool_limits(limits=1):
        checks()
