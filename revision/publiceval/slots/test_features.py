"""Synthetic alignment and history invariance checks. No held-out labels."""
from .fit import features, check_lock
import numpy as np


def main():
    classes = check_lock()["protocol"]["classes"]
    keys = [("a",0), ("b",0), ("a",2), ("b",2), ("a",4)]
    rng = np.random.default_rng(123)
    x = rng.normal(-1.5, .7, size=(len(keys), len(classes)))
    x[0, 5] = 1.
    x[1, 5] = 2.
    x[2, 5] = -.25
    x[2, 11] = 0.
    y = rng.integers(0, 2, size=x.shape)
    a, names, i, j, _ = features(keys, x, classes)
    assert np.array_equal(a[:, names.index("margin")].reshape(x.shape), x)
    assert np.array_equal(a[:, names.index("slot")], j)
    assert np.array_equal(a[:, names.index("positive")], x[i, j] >= 0.)
    assert a[4*55+5, names.index("previous")] == -.25
    assert a[4*55+5, names.index("previous_peak")] == 1.
    # Labels can influence which training rows are kept and their weights only.
    b, columns, k, l, weights = features(keys, x, classes, y)
    assert columns == names
    assert np.array_equal(b, a[k*55+l])
    assert np.all(weights[y[k, l] == 1] == 1)
    # Alter another dialogue and a later turn. Earlier rows of a must be invariant.
    xx = x.copy()
    xx[[1, 3, 4]] *= -10
    z, *_ = features(keys, xx, classes)
    earlier = (i == 0) | (i == 2)
    assert np.array_equal(a[earlier], z[earlier])
    print("PASS", len(names), "columns, train/inference alignment, strictly prior same-dialogue history")


if __name__ == "__main__":
    main()
