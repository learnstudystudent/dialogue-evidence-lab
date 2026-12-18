"""Exact acyclic orientation decision game on small labeled graphs (stdlib)."""
from functools import lru_cache
from itertools import combinations, permutations


@lru_cache(maxsize=7)
def pairs(m):
    return tuple(combinations(range(m), 2))


@lru_cache(maxsize=7)
def orders(m):
    # Bit e is 1 when edge i,j (i<j) is directed i -> j in this order.
    return tuple(sum((p[i] < p[j]) << e for e, (i, j) in enumerate(pairs(m)))
                 for p in permutations(range(m)))


def source_count(m, support, bits):
    sinks = 0  # vertices of positive in-degree (not just graph sinks)
    for e, (i, j) in enumerate(pairs(m)):
        if support >> e & 1:
            sinks |= 1 << (j if bits >> e & 1 else i)
    return m - sinks.bit_count()


class Game:
    """One bit per candidate acyclic orientation in each decision state.

    Values also computed for a weighted terminal cost equal to #sources.
    The weighted value furnishes a LOWER bound, not an implemented strategy
    for learning a model when its singleton answers are unavailable.
    """
    def __init__(self, m, support):
        if type(m) is not int or not 0 <= m <= 6:
            raise ValueError("exact game solver covers 0..6 vertices")
        if type(support) is not int or not 0 <= support < 1 << len(pairs(m)):
            raise ValueError("invalid edge set")
        self.bits = tuple(sorted({p & support for p in orders(m)}))
        self.initial = (1 << len(self.bits)) - 1
        self.filters = tuple(sum(((b >> e) & 1) << j for j, b in enumerate(self.bits))
                             for e in range(len(pairs(m))))
        self.sources = tuple(source_count(m, support, b) for b in self.bits)
        self.table = {}

    def solve(self, state):
        if not state:
            raise ValueError("no acyclic orientation consistent with these replies")
        if state in self.table:
            return self.table[state]
        if not (state & (state-1)):
            return (0, self.sources[state.bit_length()-1], None)
        plain, weighted, move = 10**9, 10**9, None
        for e, mask in enumerate(self.filters):
            pos = state & mask
            if not pos or pos == state:
                continue
            a, b, _ = self.solve(pos)
            c, d, _ = self.solve(state ^ pos)
            if max(a, c)+1 < plain:
                plain, move = max(a, c)+1, e
            weighted = min(weighted, max(b, d)+1)
        self.table[state] = (plain, weighted, move)
        return self.table[state]


def representatives(m):
    """Generate graph isomorphism representatives by deleting permutation orbits."""
    edge_id = {edge: i for i, edge in enumerate(pairs(m))}
    actions = [tuple(1 << edge_id[tuple(sorted((p[i], p[j])))] for i, j in pairs(m))
               for p in permutations(range(m))]
    todo = set(range(1 << len(pairs(m))))
    while todo:
        mask = todo.pop()
        indices = [e for e in range(len(pairs(m))) if mask >> e & 1]
        for action in actions:
            todo.discard(sum(action[e] for e in indices))
        yield mask


def game_summary(m):
    best = weighted = count = 0
    bmask = wmask = 0
    for support in representatives(m):
        count += 1
        game = Game(m, support)
        a, b, _ = game.solve(game.initial)
        if best < a:
            best, bmask = a, support
        if weighted < b:
            weighted, wmask = b, support
    p = len(pairs(m))
    return dict(m=m, graphs=count, max_orientation=best, max_source_game=weighted,
                known_singles=p+best, source_lower=p+weighted,
                lower=(4 if m == 2 else p+weighted), upper=m+p+best,
                orientation_witness=bmask, source_witness=wmask)
