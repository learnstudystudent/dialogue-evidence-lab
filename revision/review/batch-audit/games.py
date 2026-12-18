"""Independent small game tables using the NetworkX Atlas and closed relations."""
from functools import cache
from collections import Counter
import networkx as nx


def game(g):
    n = len(g)
    bits = [1 << i for i in range(n)]
    edges = [(i, j) for i, j in g.edges()]
    # A state's row i contains successors of i, including i.
    @cache
    def solve(rows):
        plain = weighted = 100
        for i, j in edges:
            if rows[i] & bits[j] or rows[j] & bits[i]:
                continue
            # All predecessors of i gain all successors of j, or vice versa.
            a = tuple(z | rows[j] if z & bits[i] else z for z in rows)
            b = tuple(z | rows[i] if z & bits[j] else z for z in rows)
            x, y = solve(a)
            u, v = solve(b)
            plain = min(plain, 1 + max(x, u))
            weighted = min(weighted, 1 + max(y, v))
        if plain < 100:
            return plain, weighted
        # No unresolved graph edges. Nodes with no proper predecessors are sources.
        count = sum(sum(bool(z & x) for z in rows) == 1 for x in bits)
        return 0, count
    optimum = solve(tuple(bits))
    solve.cache_clear()
    return optimum


if __name__ == '__main__':
    graph_count = Counter()
    expected = [(0, 0), (0, 1), (1, 2), (3, 4), (5, 6), (7, 9), (10, 12)]
    values = [(0, 0)]*7
    for g in nx.graph_atlas_g():
        n = len(g)
        if n > 6 or not n:
            continue
        graph_count[n] += 1
        a, b = game(g)
        values[n] = max(a, values[n][0]), max(b, values[n][1])
    assert values == expected
    print('atlas representatives', sorted(graph_count.items()))
    print('maxima C_m, W_m', values[1:])
