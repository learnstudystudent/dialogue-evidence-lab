"""Optimal fixed-width codes for observable complete-group hits on a known universe.

All items are integer positions 0..n-1 in an externally known list of evidence items.
raw: at most two distinct annotated sets, both together cover the list.
minimal: at most two inclusion-minimal sets, redundant annotations may cover other items.
Different APIs use different rank orders. Do not mix their bit streams.
"""
from functools import lru_cache


def universe(n):
    if type(n) is not int or n < 1:
        raise ValueError("n must be positive")
    return frozenset(range(n))


def normalize(n, groups, model):
    u = universe(n)
    if model not in ("raw", "minimal"):
        raise ValueError("model must be raw or minimal")
    family = set()
    for g in groups:
        values = tuple(g)
        if not values or not all(type(i) is int and i in u for i in values):
            raise ValueError("empty group or invalid index")
        family.add(frozenset(values))
    if not family or frozenset.union(*family) != u:
        raise ValueError("groups do not cover the public union")
    if model == "raw" and len(family) > 2:
        raise ValueError("more than two distinct original groups")
    minimal = [g for g in family if not any(h < g for h in family)]
    if len(minimal) > 2:
        raise ValueError("more than two inclusion-minimal groups")
    return sorted(minimal, key=lambda g: tuple(sorted(g)))


def capacity(n, model="raw"):
    """Number of unrestricted hit predicates. Not the number of annotation histories."""
    if type(n) is not int or n < 1:
        raise ValueError("n must be positive")
    if model == "raw":
        return (3**n - 1) // 2
    if model == "minimal":
        return (4**n - 2 * 3**n + 3 * 2**n - 2) // 2
    raise ValueError("unknown model")


def bits(count):
    if type(count) is not int or count < 1:
        raise ValueError("positive count required")
    return (count - 1).bit_length()


def as_bits(code, count):
    if type(code) is not int or not 0 <= code < count:
        raise ValueError("rank out of bounds")
    width = bits(count)
    return format(code, f"0{width}b") if width else ""


def read_bits(word, count):
    if not isinstance(word, str) or len(word) != bits(count) or not set(word) <= {"0", "1"}:
        raise ValueError("invalid bit string")
    value = int(word or "0", 2)
    if value >= count:
        raise ValueError("unused codeword")
    return value


def canonical(groups):
    return tuple(sorted(tuple(sorted(g)) for g in groups))


def ternary_encode(n, groups):
    """Raw model, no budget. Return a zero-based rank."""
    minimal = normalize(n, groups, "raw")
    a = minimal[0]
    b = minimal[1] if len(minimal) == 2 else frozenset()
    value = 0
    for i in reversed(range(n)):
        value = 3 * value + int(i in a) - int(i in b)
    return abs(value) - 1


def ternary_decode(n, code):
    count = capacity(n)
    if type(code) is not int or not 0 <= code < count:
        raise ValueError("invalid ternary rank")
    value = code + 1
    positive, negative = set(), set()
    for i in range(n):
        value, r = divmod(value, 3)
        if r == 1:
            positive.add(i)
        if r == 2:
            negative.add(i)
            value += 1
    if value or not positive:
        raise ArithmeticError("unexpected balanced digits")
    if not negative:
        return canonical([positive])
    u = universe(n)
    return canonical([u - negative, u - positive])


class Codec:
    """Enumerative rank for positive integral costs, fixed per externally known domain.

    The returned tuple is the antichain of affordable minimal groups. The empty
    tuple means constant false. Use witness() before re-encoding a decoded tuple.
    """
    def __init__(self, costs, budget=None, model="raw"):
        weights = tuple(costs)
        n = len(weights)
        self.u = universe(n)
        if not all(type(w) is int and w >= 1 for w in weights):
            raise ValueError("positive integer costs required")
        if budget is not None and (type(budget) is not int or budget < 0):
            raise ValueError("nonnegative integral budget required")
        if model not in ("raw", "minimal"):
            raise ValueError("invalid domain")
        suffix = [0] * (n + 1)
        for i in reversed(range(n)):
            suffix[i] = suffix[i + 1] + weights[i]
        self.weights = weights
        self.n = n
        self.model = model
        self.budget = min(suffix[0], budget if budget is not None else suffix[0])
        self.offset = int(self.budget == suffix[0])
        # Lexicographic group-membership symbols 0=neither, 1=left, 2=right, 3=both.
        # The first exclusive symbol must be 1. phase 0=none, 1=left, 2=both seen.
        symbols = (1, 2, 3) if model == "raw" else (0, 1, 2, 3)

        def steps(state):
            i, a, b, phase = state
            if i == n:
                return
            cost = weights[i]
            cap = suffix[i + 1]
            alphabet = (0, 1) if phase == -1 else symbols
            for symbol in alphabet:
                if symbol == 2 and phase == 0:
                    continue
                na = a - (cost if symbol & 1 else 0)
                nb = b - (cost if symbol & 2 else 0)
                if min(na, nb) < 0:
                    continue
                mode = phase
                if symbol == 1 and phase == 0:
                    mode = 1
                if symbol == 2 and phase == 1:
                    mode = 2
                yield symbol, (i + 1, min(na, cap), min(nb, cap), mode)

        @lru_cache(None)
        def ways(state):
            i, a, b, phase = state
            if i == n:
                return int(phase in (-1, 2))
            left = n - i
            if phase == -1:
                if a >= suffix[i]:
                    return 2**left
            else:
                if 2 - phase > left or (model == "raw" and a + b < suffix[i]):
                    return 0
                if min(a, b) >= suffix[i]:
                    q = len(symbols)
                    if phase == 2:
                        return q**left
                    if phase == 1:
                        return q**left - (q - 1)**left
                    return (q**left - 2 * (q - 1)**left + (q - 2)**left) // 2
            return sum(ways(next_state) for _, next_state in steps(state))

        self._steps = steps
        self._ways = ways
        self._single = (0, self.budget, 0, -1)
        self._pair = (0, self.budget, self.budget, 0)
        self.single_or_zero = ways(self._single) - self.offset
        self.pair_count = ways(self._pair)
        self.count = self.single_or_zero + self.pair_count
        self.width = bits(self.count)

    def encode(self, groups):
        reduced = normalize(self.n, groups, self.model)
        visible = [g for g in reduced if sum(self.weights[i] for i in g) <= self.budget]
        if len(visible) <= 1:
            a = visible[0] if visible else frozenset()
            b = frozenset()
            state = self._single
            rank = -self.offset
        else:
            a, b = visible
            if min(a ^ b) in b:
                a, b = b, a
            state = self._pair
            rank = self.single_or_zero
        for i in range(self.n):
            desired = int(i in a) + 2 * int(i in b)
            for symbol, next_state in self._steps(state):
                if symbol == desired:
                    state = next_state
                    break
                rank += self._ways(next_state)
            else:
                raise ArithmeticError("invalid encoder transition")
        if not (0 <= rank < self.count and self._ways(state) == 1):
            raise ArithmeticError("rank outside domain")
        return rank

    def decode(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("rank out of bounds")
        if rank < self.single_or_zero:
            state = self._single
            rank += self.offset
        else:
            state = self._pair
            rank -= self.single_or_zero
        a, b = set(), set()
        for i in range(self.n):
            for symbol, next_state in self._steps(state):
                count = self._ways(next_state)
                if rank >= count:
                    rank -= count
                    continue
                if symbol & 1:
                    a.add(i)
                if symbol & 2:
                    b.add(i)
                state = next_state
                break
            else:
                raise ArithmeticError("invalid decoder transition")
        if rank or self._ways(state) != 1:
            raise ArithmeticError("unexpected suffix")
        return canonical(g for g in (a, b) if g)

    def witness(self, rank):
        """Restore a legal representative. This is not the original annotation family."""
        groups = self.decode(rank)
        if set().union(*groups) != self.u:
            return groups + (tuple(range(self.n)),)
        return groups

    def hit(self, rank, candidate):
        x = set(candidate)
        if not all(type(i) is int and i in self.u for i in x):
            raise ValueError("invalid query")
        if sum(self.weights[i] for i in x) > self.budget:
            raise ValueError("query exceeds budget")
        return any(x.issuperset(g) for g in self.decode(rank))
