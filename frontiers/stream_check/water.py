"""Wang & Wong (arXiv:1305.1694), Algorithm 1 and section 2.2.

The display controller takes current text or timer events only. Offline integration
evaluates that same controller for each interval of its one shared random draw.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import count
from math import expm1
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "streaming"))
from display import Display, FAST, SLOW, audit, replay, conflicts, minimum_cover


@lru_cache(None)
def below_e1(q):
    """Exact q < e-1 for rational q. Tail after 1/n! is < 1/(n! n)."""
    part, term = Q(0), Q(1)
    for n in count(1):
        term /= n
        part += term
        if q <= part:
            return True
        if q >= part + term / n:
            return False


@lru_cache(None)
def water_level(sorted_active):
    """Return y in units alpha=1/(e-1); None denotes the saturated y=1.

    Omit saturated neighbors. For each k >= 2, the k smallest levels
    impose (k-1)*y <= alpha + sum(y_i for i <= k).
    """
    total, best = Q(1), None
    for k, old in enumerate(sorted_active, 1):
        total += old
        if k >= 2:
            candidate = total / (k - 1)
            if best is None or candidate < best:
                best = candidate
    if best is None or not below_e1(best):
        return None
    return best


@dataclass(frozen=True)
class Exact:
    """a + b/(e-1). Floating conversion is for the summary only."""
    a: Q = Q(0)
    b: Q = Q(0)

    def __add__(self, other):
        return Exact(self.a + other.a, self.b + other.b)

    def times(self, scalar):
        return Exact(self.a * scalar, self.b * scalar)

    def leq(self, other):
        a, b = Q(other.a - self.a), Q(other.b - self.b)
        if not a:
            return b >= 0
        return below_e1(-b / a) if a > 0 else not below_e1(-b / a)

    def number(self):
        return float(self.a) + float(self.b) / expm1(1)

    def coefficients(self):
        return [str(self.a), str(self.b)]


class WaterDisplay(Display):
    """Online display. One draw per stream. No caller-supplied offline plan."""
    def __init__(self, theta=None, *, scaled=False):
        super().__init__("guard", FAST, SLOW)
        self.theta = Q(random.random() if theta is None else theta)
        self.scaled = scaled   # for quadrature only, theta here means t/alpha
        if self.theta < 0 or (not below_e1(self.theta) if scaled else self.theta > 1):
            raise ValueError("threshold outside [0,1]")
        self.left = {}        # last left potential in units alpha, or None if saturated
        self.right = {}       # y rather than the right potential 1-y
        self.edges = set()

    def _uncovered_right(self, q):
        # t < y iff the right vertex is not selected by section 2.2.
        if q is None:
            return self.scaled or self.theta < 1
        if self.scaled:
            return self.theta < q
        return not self.theta or not below_e1(q / self.theta)

    def _publish(self, t):
        # Handle *every* due ordinary word, even if another intervention
        # has already shown it. The fractional state never sees the draw.
        for i, word in enumerate(self.live):
            if word.changed or t != word.birth + self.fast:
                continue
            neighbors = [w.uid for w in self.live[:i]
                         if w.changed and t < w.birth + self.slow]
            active = []
            for uid in neighbors:
                self.edges.add((uid, word.uid))
                old = self.left.setdefault(uid, Q(0))
                if old is not None:
                    active.append(old)
            q = water_level(tuple(sorted(active)))
            for uid in neighbors:
                if self.left[uid] is not None:
                    self.left[uid] = None if q is None else max(q, self.left[uid])
            self.right[word.uid] = q
            if self._uncovered_right(q):
                self.shown = max(self.shown, i + 1)
        # Once per tick: release naturally ready words and enforce 600 ms.
        # The superclass emits a single frame after the whole batch.
        super()._publish(t)

    def fractional_cover(self):
        left = sum((Exact(1, 0) if x is None else Exact(0, x)
                    for x in self.left.values()), Exact())
        right = sum((Exact(1, -x) for x in self.right.values() if x is not None), Exact())
        return left + right


def threshold_intervals(levels):
    cuts = sorted({Q(0)} | {q for q in levels if q is not None})
    for lo, hi in zip(cuts, cuts[1:]):
        yield (lo + hi) / 2, Exact(0, hi - lo)
    lo = cuts[-1]
    upper = Q(1)
    while not below_e1(lo + upper):
        upper /= 2
    yield lo + upper, Exact(1, -lo)


def metrics(frames):
    z = audit(frames)
    assert z["hard"] == 0
    return dict(early=z["early"], late=z["late"], violations=z["violations"],
                erasures=z["erasures"], rewrite_events=z["rewrite_events"],
                delay_us=sum(z["delays"]))


def compare(trace):
    # The dry pass discovers every possible cut. At no point does the
    # controller receive those cuts or the offline solution as input.
    probe = WaterDisplay(0)
    frames = replay(trace, probe)
    graph = conflicts(frames)
    assert probe.edges == {(i, j) for (kind, i), j in graph.edges if kind == "early"}
    misses, value = minimum_cover(graph)
    plain = {p: metrics(replay(trace, Display(p))) for p in ("deadline", "matching")}
    plain["offline"] = metrics(replay(trace, Display("offline", offline_misses=misses)))
    opt = plain["offline"]["violations"]
    assert value == opt * (graph.revoked + 1) + plain["offline"]["erasures"]
    expected = {k: Exact() for k in plain["offline"]}
    expected_cover, total = Exact(), Exact()
    pieces = 0
    for threshold, mass in threshold_intervals(probe.right.values()):
        display = WaterDisplay(threshold, scaled=True)
        trajectory = replay(trace, display)
        result = metrics(trajectory)
        assert display.left == probe.left and display.right == probe.right
        left = {i for i, q in display.left.items() if q is None or q >= threshold}
        right = {j for j, q in display.right.items() if q is not None and q <= threshold}
        assert all(i in left or j in right for i, j in display.edges)
        early = {w.uid for f in trajectory if not f.final for w in f.live[:f.shown]
                 if w.changed and f.t < w.birth + SLOW}
        late = {w.uid for f in trajectory if not f.final for w in f.live[f.shown:]
                if not w.changed and f.t == w.birth + FAST}
        assert early <= left and late <= right
        assert result["early"] == len(early) and result["late"] == len(late)
        assert opt <= result["violations"]
        expected_cover += mass.times(len(left) + len(right))
        for k, v in result.items():
            expected[k] += mass.times(v)
        pieces += 1
        total += mass
    assert total == Exact(1, 0)
    assert expected_cover == probe.fractional_cover()
    assert expected["violations"].leq(expected_cover)
    assert expected_cover.leq(Exact(opt, opt))
    return plain, expected, expected_cover, pieces
