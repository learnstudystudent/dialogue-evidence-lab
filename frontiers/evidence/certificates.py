"""Checkable positive and negative certificates for additive threshold scoring."""
from collections import Counter
from itertools import combinations
from dataclasses import dataclass

from evidence_bounds import Margins, hit


def _key(g):
    return len(g), tuple(sorted(g))


@dataclass(frozen=True)
class Threshold:
    weights: dict
    cutoff: int

    def score(self, items):
        return int(sum(self.weights.get(i, 0) for i in items) >= self.cutoff)

    def verify(self, mins, k):
        """Check positives and search for ANY false positive with <= k items.

        This verifier does not rely on the nested construction. Nonnegative
        weights suffice for pruning. Zero-weight items cannot create a false
        positive that a subset of positive-weight items does not already give.
        """
        if any(w < 0 for w in self.weights.values()):
            return False
        if any(not self.score(g) for g in mins if len(g) <= k):
            return False
        order = sorted((w, j) for j, w in self.weights.items() if w > 0)[::-1]
        sums = [0]
        for w, _ in order:
            sums.append(sums[-1] + w)

        def false_positive(i, chosen, total):
            if hit(mins, chosen):
                return False
            if total >= self.cutoff:
                return True
            slots = k - len(chosen)
            end = min(len(order), i + slots)
            if total + sums[end] - sums[i] < self.cutoff:
                return False
            w, j = order[i]
            return (false_positive(i + 1, chosen | {j}, total + w) or
                    false_positive(i + 1, chosen, total))
        return not false_positive(0, frozenset(), 0)


def nested(mins):
    """Compile a monotone linear read-once expression to integer weights.

    Return None for scores outside this sufficient class. None is not a negative
    certificate of threshold representability.
    """
    if not mins:
        return Threshold({}, 1)
    if frozenset() in mins:
        return Threshold({}, 0)
    core = frozenset.intersection(*mins)
    if core:
        sub = nested(frozenset(g - core for g in mins))
        if sub is None:
            return None
        weight = sum(sub.weights.values()) + 1
        return Threshold(sub.weights | dict.fromkeys(core, weight),
                         sub.cutoff + len(core) * weight)
    single = {next(iter(g)) for g in mins if len(g) == 1}
    if single:
        sub = nested(frozenset(g for g in mins if len(g) > 1))
        if sub is None:
            return None
        return Threshold(sub.weights | dict.fromkeys(single, sub.cutoff), sub.cutoff)
    return None


@dataclass(frozen=True)
class Swap:
    left: frozenset
    right: frozenset
    new_left: frozenset
    new_right: frozenset

    def verify(self, rows, k):
        p, q, r, s = self.left, self.right, self.new_left, self.new_right
        if not (len(p) == len(r) <= k and len(q) == len(s) <= k):
            return False
        if not (p | q == r | s and p & q == r & s):
            return False
        if not (hit(rows, p) and hit(rows, q) and not hit(rows, r) and not hit(rows, s)):
            return False
        changed = self.regroup(rows)
        model = Margins.of(rows)
        if model != Margins.of(changed):
            return False
        return (not hit(changed, p) and hit(changed, r)
                and model.paired(p, r) == (-1, 1))

    def regroup(self, rows):
        # Preserve row sizes even when identical annotations were submitted.
        counts = Counter(rows)
        remaining = {self.left: counts[self.left], self.right: counts[self.left]}
        changed = []
        for old in rows:
            new = old
            if remaining.get(old, 0):
                remaining[old] -= 1
                new = self.new_left if old == self.left else self.new_right
            changed.append(new)
        if any(remaining.values()):
            raise ValueError("the less frequent group must be on the left")
        return tuple(changed)


def find_swap(rows, mins):
    """Single exchange of two minimal true sets into two false sets."""
    counts = Counter(rows)
    for p, q in combinations(sorted(mins, key=_key), 2):
        if counts[p] > counts[q]:
            p, q = q, p
        for x in sorted(p - q):
            for y in sorted(q - p):
                r, s = (p - {x}) | {y}, (q - {y}) | {x}
                if not hit(rows, r) and not hit(rows, s):
                    return Swap(p, q, r, s)
    return None
