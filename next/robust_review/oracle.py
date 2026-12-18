"""Independent transportation LP and mixed-integer regret oracles.

No project imports. All intervals are listed by their zero-based inclusive
(left, right) endpoints. Input masses are exact integer units.
"""
from __future__ import annotations

import numpy as np
import warnings
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csr_matrix


def require(ok, note):
    if not ok:
        raise AssertionError(note)


def quantile_matching(start, end):
    """Greedily pair the lowest outstanding endpoints. Does not use width-three identities."""
    a, b = list(map(int, start)), list(map(int, end))
    require(len(a) == len(b) and sum(a) == sum(b), "unbalanced marginals")
    out = {}
    i = j = 0
    while i < len(a) and j < len(b):
        if not a[i]:
            i += 1
            continue
        if not b[j]:
            j += 1
            continue
        amount = min(a[i], b[j])
        out[i, j] = amount
        a[i] -= amount
        b[j] -= amount
    require(not any(a) and not any(b), "unpaired mass")
    return out


class Transport:
    def __init__(self, start, end, breaks=None, width=3):
        s, e = np.asarray(start, dtype=np.int64), np.asarray(end, dtype=np.int64)
        self.n = n = len(s)
        require(n > 0 and e.shape == s.shape == (n,), "shape")
        require(min(s) >= 0 and min(e) >= 0 and int(s.sum()) == int(e.sum()), "margins")
        require(0 < width, "positive width")
        self.width = width
        self.total = int(s.sum())
        # Scale large raw scores by an exact binary power in the mixed-integer
        # problem. The transportation witness is always re-solved in raw units.
        self.scale = float(1 << max(0, self.total.bit_length() - 15))
        self.start, self.end = s, e
        self.breaks = np.zeros(n, bool) if breaks is None else np.asarray(breaks, bool)
        self.edges = [(i, j) for i in range(n) for j in range(i, min(n, i + width))
                      if not self.breaks[i:j].any()]
        self.m = m = len(self.edges)
        self.left, self.right = np.asarray(self.edges).T
        self.rhs = np.r_[s, e]
        self.incidence = csr_matrix((np.ones(2 * m), (np.r_[self.left, n + self.right],
                                                       np.tile(np.arange(m), 2))), shape=(2 * n, m))
        self.upper = np.minimum(s[self.left], e[self.right])

    def coverage(self, x):
        mask = np.asarray(x, dtype=bool)
        require(mask.shape == (self.n,), "candidate")
        excluded = np.r_[0, np.cumsum(~mask)]
        return (excluded[self.right + 1] == excluded[self.left]).astype(np.int64)

    def validate(self, mass):
        w = np.asarray(mass)
        require(len(w) == self.m and np.min(w) >= 0, "joint nonnegativity")
        require(np.array_equal(self.incidence @ w, self.rhs), "joint margins")
        return w

    def from_table(self, w):
        require(w.shape == (self.n, self.width), "end-indexed table shape")
        values = np.asarray(w)[self.right, self.right - self.left]
        require((w >= 0).all() and int(w.sum()) == int(values.sum()), "outside support")
        return self.validate(values)

    def to_table(self, values):
        w = np.zeros((self.n, self.width), dtype=np.int64)
        w[self.right, self.right - self.left] = values
        return w

    def fifo(self):
        pairs = quantile_matching(self.start, self.end)
        return self.validate(np.asarray([pairs.get(k, 0) for k in self.edges], dtype=np.int64))

    def lp(self, coefficient, maximize=True, allow_infeasible=False):
        """Integer margins give integer vertices in bipartite transportation."""
        coef = np.asarray(coefficient, np.int64)
        res = linprog(-coef if maximize else coef, A_eq=self.incidence, b_eq=self.rhs,
                      bounds=(0, None), method="highs-ds")
        if allow_infeasible and res.status == 2:
            return None
        require(res.success, ("LP", res.message))
        w = self.validate(np.rint(res.x).astype(np.int64))
        value = int(w @ coef)
        require(abs(res.fun - (-value if maximize else value)) < 1e-4, "LP objective")
        return value, w

    def pair(self, x, y):
        coefficient = self.coverage(x) - self.coverage(y)
        return (self.lp(coefficient, False)[0], self.lp(coefficient, True)[0])

    def feasible(self, x, costs, k, cap):
        return int(x.sum()) <= k and (cap is None or int(x @ costs) <= cap)

    def _solve(self, objective, integer, upper, rows, lower, bounds, presolve=True):
        with warnings.catch_warnings():
            # SciPy passes these HiGHS tolerances through to its numerical backend.
            warnings.filterwarnings("ignore", message="Unrecognized options detected.*", category=RuntimeWarning)
            res = milp(c=objective, integrality=integer, bounds=Bounds(np.zeros(len(upper)), upper),
                       constraints=LinearConstraint(csr_matrix(np.asarray(rows, dtype=float)), lower, bounds),
                       options={"presolve": presolve, "mip_rel_gap": 0., "time_limit": 45.,
                                "mip_feasibility_tolerance": 1e-9, "primal_feasibility_tolerance": 1e-8,
                                "dual_feasibility_tolerance": 1e-9, "mip_abs_gap": 1e-8})
        require(res.success, ("MIP", res.status, res.message))
        require(self.scale * abs(res.fun - res.mip_dual_bound) < .25, "nonzero solver gap")
        return res

    def adversary(self, x, costs, k, cap):
        """Maximize score_z(y) - score_z(x) jointly over y and legal coupling z.

        Variables [z_e, credited_mass_e, selected_i]. For every cell e, credited
        mass is upper bounded by z_e and by M_e times each selected bit in e.
        """
        m, n = self.m, self.n
        require(self.feasible(x, costs, k, cap), "infeasible fixed selection")
        count = 2 * m + n
        rows = [list(row) + [0.] * (m + n) for row in self.incidence.toarray()]
        lo, hi = list(self.rhs / self.scale), list(self.rhs / self.scale)
        for j, (left, right) in enumerate(self.edges):
            a = np.zeros(count)
            a[m+j], a[j] = 1, -1
            rows.append(a)
            for i in range(left, right + 1):
                a = np.zeros(count)
                a[m+j], a[2*m+i] = 1, -int(self.upper[j]) / self.scale
                rows.append(a)
        lo += [-np.inf] * (len(rows) - len(lo))
        hi += [0] * (len(rows) - len(hi))
        for vec, target in ((np.ones(n), k), (costs, cap)):
            if target is not None:
                rows.append(np.r_[np.zeros(2*m), vec])
                lo.append(-np.inf)
                hi.append(target)
        obj = np.r_[self.coverage(x), -np.ones(m), np.zeros(n)]
        integrality = np.r_[np.zeros(2*m), np.ones(n)]
        sol = self._solve(obj, integrality, np.r_[self.upper / self.scale, self.upper / self.scale,
                                                 np.ones(n)], rows, lo, hi)
        y = sol.x[2*m:] > .5
        require(self.feasible(y, costs, k, cap), "MIP rival infeasible")
        # Restore an exact integral witness by a second continuous LP with y fixed.
        value, witness = self.lp(self.coverage(y) - self.coverage(x))
        require(abs(self.scale * sol.fun + value) < .25, ("MIP and LP", self.scale * sol.fun, value))
        return value, y, witness

    def master(self, cuts, costs, k, cap):
        """Minimize worst regret over a subset of known feasible rival-coupling pairs."""
        n, m = self.n, self.m
        # Variables [x_i, covered_e, regret]. covered_e can be relaxed to [0,1].
        rows, lo, hi = [], [], []
        for vec, target in ((np.ones(n), k), (costs, cap)):
            if target is not None:
                rows.append(np.r_[vec, np.zeros(m + 1)])
                lo.append(-np.inf)
                hi.append(target)
        for j, (l, r) in enumerate(self.edges):
            for i in range(l, r + 1):
                a = np.zeros(n + m + 1)
                a[n+j], a[i] = 1, -1
                rows.append(a)
                lo.append(-np.inf)
                hi.append(0)
        for value, mass in cuts:
            rows.append(np.r_[np.zeros(n), mass / self.scale, 1])
            lo.append(value / self.scale)
            hi.append(np.inf)
        objective = np.r_[np.zeros(n + m), 1]
        integer = np.r_[np.ones(n + m), 0]
        upper = np.r_[np.ones(n + m), self.total / self.scale]
        sol = self._solve(objective, integer, upper, rows, lo, hi, presolve=False)
        x = sol.x[:n] > .5
        require(self.feasible(x, costs, k, cap), "MIP master infeasible")
        lower = max([0] + [value - int(self.coverage(x) @ mass) for value, mass in cuts])
        require(abs(lower - self.scale * sol.fun) < .25, ("MIP lower bound", lower, self.scale * sol.fun))
        return lower, x

    def minimax(self, costs, k, cap, initial, max_rounds=100):
        """Cut generation. Numerical audit on small data, not a production solver."""
        best, x_best = self.total + 1, None
        x = initial.copy()
        cuts = []
        previous = -1
        for step in range(1, max_rounds + 1):
            value, y, z = self.adversary(x, costs, k, cap)
            if value < best:
                best, x_best = value, x.copy()
            cuts.append((int(self.coverage(y) @ z), z))
            lower, x = self.master(cuts, costs, k, cap)
            require(previous <= lower <= best, ("cut progress", previous, lower, best))
            if lower == best:
                return best, x_best, step
            previous = lower
        raise RuntimeError("cut generation did not converge within the configured rounds")
