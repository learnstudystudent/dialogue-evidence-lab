"""Exhaust irreducible simple paths in one contiguous block. Standard library only."""

from itertools import combinations


def inspect(n, h, records):
    choices = [sum(1 << i for i in s) for k in range(n+1) for s in combinations(range(n), k)]
    # IDs 0..n-1 are left vertices, n..2n-1 right vertices.
    graph = [[n+r for r in range(l, min(l+h, n))] for l in range(n)]
    graph += [[l for l in range(max(0, r-h+1), r+1)] for r in range(n)]

    def walk(path, edges):
        if edges:
            records["paths"] += 1
            e = 1 - sum(sign for _, sign in edges)
            lo = hi = 0
            for index, selected in enumerate(choices):
                change = sum(sign for mask, sign in edges if mask & selected == mask)
                lo, hi = min(lo, change), max(hi, change)
                k = selected.bit_count()
                if not k or index + 1 < len(choices) and k == choices[index + 1].bit_count():
                    continue
                records["checks"] += 1
                limit = 1 if h == 1 else k if h == 2 else k + e
                if not 0 <= e <= 2 or hi - lo > limit:
                    raise AssertionError((n, h, k, path, edges, hi-lo, limit))
                if hi - lo > k + 1:
                    records["exceptions_to_naive_bound"] += 1
                    records.setdefault("first", (n, h, k, [
                        (sign, mask.bit_length() - mask.bit_count() + 1, mask.bit_length())
                        for mask, sign in edges
                    ], lo, hi))
        u = path[-1]
        for v in graph[u]:
            if v in path:
                continue
            if v >= n and any(v in graph[t] for t in path[:-1] if t < n):
                continue
            l, r = sorted((u, v))
            mask = sum(1 << i for i in range(l, r-n+1))
            walk(path + [v], edges + [(mask, 1 if u < n else -1)])

    for start in range(2*n):
        walk([start], [])


if __name__ == "__main__":
    result = dict(paths=0, checks=0, exceptions_to_naive_bound=0)
    for n in range(1, 8):
        for h in range(1, n+1):
            inspect(n, h, result)
    print(result)
