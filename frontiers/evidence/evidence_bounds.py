"""Sharp bounds for the same annotation underlying two top-k sets (Python >=3.10).

Groups are nonempty sets of zero-based integer item indices. Multiple rows may be
identical, as in annotations from different people. A repeated item within a row
is counted once. No item has zero degree. Group identities carry no information.
"""
from collections import deque
from dataclasses import dataclass
from functools import lru_cache


def minimal(groups):
    unique = frozenset(groups)
    return frozenset(g for g in unique if not any(h < g for h in unique))


def hit(groups, items):
    return int(any(g <= items for g in groups))


@dataclass(frozen=True)
class Roles:
    """Encode the Boolean predicate, never the original annotations."""
    required: frozenset
    optional: frozenset
    fallback: frozenset

    @classmethod
    def encode(cls, groups):
        mins = minimal(groups)
        required = frozenset.intersection(*mins)
        optional = frozenset.union(*mins) - required
        # An explicit escape is essential. Item roles alone do not imply OR.
        simple = all(len(g - required) <= 1 for g in mins)
        return cls(required, optional, frozenset() if simple else mins)

    def decode(self):
        if self.fallback:
            return self.fallback
        if not self.optional:
            return frozenset((self.required,))
        return frozenset(self.required | {j} for j in self.optional)

    def score(self, items):
        if self.fallback:
            return hit(self.fallback, items)
        return int(self.required <= items and (not self.optional or not self.optional.isdisjoint(items)))


def qrels_bounds(n, a, b, smallest=1):
    """With smallest=1 this also gives the sharp extrema for union alone.

    The distinction between smallest=1 and an *unknown* minimum disappears for
    the extrema when neither a nor b is forced by the minimum: see README.
    """
    if not 1 <= smallest <= n:
        raise ValueError("invalid minimum")
    a, b = a & frozenset(range(n)), b & frozenset(range(n))
    def upper(x, y):
        if len(x) >= smallest and x - y:
            return 1
        if len(y) == n and len(x) < smallest:
            return -1
        return 0
    return -upper(b, a), upper(a, b)


class _Network:
    """Integral maximum flow. Each edge stores a pointer to its residual reverse."""
    def __init__(self, size):
        self.adj = [[] for _ in range(size)]

    def add(self, u, v, cap):
        fwd = [v, cap, None]
        rev = [u, 0, fwd]
        fwd[2] = rev
        self.adj[u].append(fwd)
        self.adj[v].append(rev)
        return fwd

    def run(self, src, sink):
        # BFS augmenting paths. FEVER annotations have few incidences.
        total = 0
        while True:
            parent = [None] * len(self.adj)
            parent[src] = True
            queue = deque([src])
            while queue and parent[sink] is None:
                u = queue.popleft()
                for edge in self.adj[u]:
                    v, cap, _ = edge
                    if cap and parent[v] is None:
                        parent[v] = edge
                        queue.append(v)
            if parent[sink] is None:
                return total
            v = sink
            while v != src:
                edge = parent[v]
                edge[1] -= 1
                edge[2][1] += 1
                v = edge[2][0]
            total += 1


def _realizable(sizes, degrees):
    """Gale-Ryser for a binary matrix with prescribed margins."""
    degrees = sorted(degrees, reverse=True)
    if any(d < 0 or d > len(sizes) for d in degrees) or sum(sizes) != sum(degrees):
        return False
    left = 0
    for k, size in enumerate(sorted(sizes, reverse=True), 1):
        left += size
        if left > sum(min(d, k) for d in degrees):
            return False
    return True


@dataclass(frozen=True)
class Margins:
    sizes: tuple
    degrees: tuple

    @classmethod
    def of(cls, groups):
        sizes = tuple(sorted(map(len, groups)))
        n = len(frozenset.union(*groups))
        degrees = tuple(sum(j in row for row in groups) for j in range(n))
        if not sizes or not sizes[0] or not all(degrees) or sum(sizes) != sum(degrees):
            raise ValueError("expected nonempty rows over consecutive indices 0..n-1")
        return cls(sizes, degrees)

    @property
    def universe(self):
        return frozenset(range(len(self.degrees)))

    def _flow(self, chosen, allow, forbid):
        """Constrain row chosen to lie in allow, and all rows to escape forbid."""
        n, m = len(self.degrees), len(self.sizes)
        src, sink = n + 2 * m, n + 2 * m + 1
        network = _Network(sink + 1)
        links = [[] for _ in self.sizes]
        for j, d in enumerate(self.degrees):
            network.add(src, j, d)
        for i, r in enumerate(self.sizes):
            row, gate = n + i, n + m + i
            network.add(row, sink, r)
            network.add(gate, row, r - 1)
            for j in range(n):
                if i == chosen and j not in allow:
                    continue
                edge = network.add(j, gate if j in forbid else row, 1)
                links[i].append((j, edge))
        if network.run(src, sink) != sum(self.sizes):
            return None
        return tuple(frozenset(j for j, edge in line if edge[1] == 0) for line in links)

    @lru_cache(maxsize=16384)
    def witness(self, allow=None, forbid=frozenset()):
        """Construct one admissible matrix. allow=None imposes no positive hit."""
        if len(self.universe - forbid) == 0:
            return None
        if allow is None:
            return self._flow(None, None, forbid)
        allow = allow & self.universe
        if not allow - forbid or len(allow) < self.sizes[0]:
            return None
        for i, size in enumerate(self.sizes):
            if size > len(allow):
                break
            if i and size == self.sizes[i - 1]:
                continue
            result = self._flow(i, allow, forbid)
            if result is not None:
                return result
        return None

    def single(self, items):
        items = self.universe & items
        if len(items) < self.sizes[0]:
            return 0, 0
        if items == self.universe:
            return 1, 1
        return (int(self.witness(forbid=items) is None),
                int(self.witness(allow=items) is not None))

    def paired(self, a, b):
        a, b = self.universe & a, self.universe & b
        if a == b:
            return 0, 0
        la, ua = self.single(a)
        lb, ub = self.single(b)
        if la == ua or lb == ub:
            return la - ub, ua - lb
        return (-int(self.witness(b, a) is not None),
                int(self.witness(a, b) is not None))

    def function_ambiguous(self, groups):
        """Does ANY subset change its hit value in another admissible matrix?

        A lost minimal positive or a new smallest row is necessary and sufficient.
        Checking single-item neighbors of observed smallest rows suffices since
        the feasible smallest-row exchange graph is connected. See README.
        """
        mins = minimal(groups)
        if any(self.witness(forbid=g) is not None for g in mins):
            return True
        size = self.sizes[0]
        candidates = {g for g in mins if len(g) == size}
        if size == len(self.universe) or self.sizes[-1] == 1:
            return False
        for g in candidates:
            for j in g:
                for k in self.universe - g:
                    alt = (g - {j}) | {k}
                    if alt in candidates:
                        continue
                    remaining = tuple(d - (i in alt) for i, d in enumerate(self.degrees))
                    if _realizable(self.sizes[1:], remaining):
                        return True
        return False
