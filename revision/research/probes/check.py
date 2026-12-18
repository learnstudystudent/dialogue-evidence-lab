"""Self-contained verification. No data or internet required."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random
import argparse
import json
from pathlib import Path

if __package__:
    from .game import Game, game_summary, pairs, representatives
    from .pair_probe import blocks, learn
else:
    from game import Game, game_summary, pairs, representatives
    from pair_probe import blocks, learn


def require(ok, *extra):
    if not ok:
        raise AssertionError(extra)


def poset_solver(m, support):
    """Second minimax by transitive closure, no permutation enumeration."""
    edges = [(i, j) for e, (i, j) in enumerate(pairs(m)) if support >> e & 1]

    def extend(reach, i, j):
        new = reach[j] | 1 << j
        return tuple(row | new if u == i or row >> i & 1 else row
                     for u, row in enumerate(reach))

    @lru_cache(None)
    def solve(reach):
        best = source_penalty = 999
        for i, j in edges:
            if (reach[i] >> j | reach[j] >> i) & 1:
                continue
            a, b = solve(extend(reach, i, j))
            c, d = solve(extend(reach, j, i))
            best = min(best, 1+max(a, c))
            source_penalty = min(source_penalty, 1+max(b, d))
        if best == 999:
            destinations = 0
            for row in reach:
                destinations |= row
            return 0, m - destinations.bit_count()
        return best, source_penalty

    result = solve((0,)*m)
    solve.cache_clear()
    return result


def run_game_checks():
    report = []
    for m in range(1, 7):
        row = game_summary(m)
        checked = 0
        supports = (representatives(m) if m <= 5 else
                    {row["orientation_witness"], row["source_witness"], (1 << 15)-1})
        for mask in supports:
            game = Game(m, mask)
            require(game.solve(game.initial)[:2] == poset_solver(m, mask), m, mask)
            checked += 1
        require(row["graphs"] == (1,2,4,11,34,156)[m-1], row)
        row["dual_solver_graphs"] = checked
        report.append(row)
    return report


def check_design():
    for m in range(2, 151):
        edges = set()
        for clique in blocks(tuple(range(m))):
            require(2 <= len(clique) <= 6, m, clique)
            for i, j in combinations(clique, 2):
                u, v = sorted([i, j])
                require(0 <= u < v < m and (u,v) not in edges, m, clique)
                edges.add((u,v))
        require(len(edges) == comb(m, 2), m, len(edges))


def execute(a, order, command):
    # Solve the direct structural equations in a reference interpreter.
    x = [0]*len(order)
    for j in order:
        x[j] = command[j] if j in command else sum(x[i]*a[i][j] for i in order)
    return x[-1]


def check_model(a, order, supplied):
    m = len(a)-1
    singles = tuple(execute(a, order, {i:1}) for i in range(m))
    asked = set()

    def oracle(cmd):
        key = tuple(sorted(cmd.items()))
        require(key not in asked and 1 <= len(cmd) <= 2, key)
        asked.add(key)
        return execute(a, order, cmd)

    model = learn(m, oracle, singles=singles if supplied else None)
    require(model.calls == len(asked), m)
    require(model.singleton_calls == (0 if supplied else m), m)
    for i in range(m):
        require(model.apply({i: 1}) == singles[i], i, singles)
    for i, j in combinations(range(m), 2):
        for u, v in ((1,0), (0,1), (2,-3)):
            cmd = {i:u, j:v}
            require(model.apply(cmd) == execute(a, order, cmd), m, a, order, cmd, model)
    return model.calls


def check_models():
    rng = Random(314159)
    count = 0
    for m in range(1, 5):
        order = list(range(m+1))
        # Exhaust all ternary edge values in one order for m <= 3.
        for values in product((-1, 0, 1), repeat=comb(m+1, 2) if m <= 3 else 0):
            a = [[0]*(m+1) for _ in order]
            for (i, j), v in zip(combinations(order, 2), values):
                a[i][j] = v
            for supplied in (False, True):
                check_model(a, order, supplied)
                count += 1
    random_count = 0
    for m in (2,3,4,5,6,7,12,19):
        for r in range(10):
            order = list(range(m+1))
            rng.shuffle(order)
            a = [[0]*(m+1) for _ in order]
            for i, j in combinations(order, 2):
                a[i][j] = Fraction(rng.randrange(-2, 3), rng.randint(1, 3))
            check_model(a, order, r%2 == 0)
            random_count += 1
    return dict(structural_runs=count, shuffled_rational_runs=random_count)


def check_tight_examples(rows):
    checked = 0
    for row in rows:
        p, mask = row["m"], row["orientation_witness"]
        game = Game(p, mask)
        state = game.initial
        while True:
            _, _, e = game.solve(state)
            if e is None:
                break
            yes = state & game.filters[e]
            state = max((yes, state ^ yes), key=lambda z: game.solve(z)[0])
        bits = game.bits[state.bit_length()-1]
        for zeros in (0, 2):
            m = p + zeros
            h = [[int(i == j) for j in range(m+1)] for i in range(m+1)]
            for i in range(p):
                h[i][m] = 1
                for z in range(p,m):
                    h[z][i] = -2
            for e, (i, j) in enumerate(pairs(p)):
                if mask >> e & 1:
                    if not bits >> e & 1:
                        i, j = j, i
                    h[i][j] = 1
            left = set(range(m+1))
            order = []
            while left:
                u = next(i for i in left if not any(h[j][i] for j in left if j != i))
                left.remove(u)
                order.append(u)
            # Direct equation A from H = I + AH.
            a = [[0]*(m+1) for _ in order]
            for i in order:
                for j in order:
                    if i != j:
                        a[i][j] = h[i][j] - sum(a[i][b]*h[b][j] for b in order)
            expected = row["known_singles"] + p*zeros
            require(check_model(a, order, True) == expected, p, zeros)
            require(check_model(a, order, False) == expected+m, p, zeros)
            checked += 2
    return checked


def check_reduction():
    """Enumerate small orientation game adversaries, including one-sided first queries."""
    scenarios = changed_sources = 0
    for m in range(1,5):
        for mask in range(1 << comb(m, 2)):
            game = Game(m, mask)
            for bits in game.bits:
                for pattern in range(4):
                    src = set(range(m))
                    hidden = {}
                    for e, (i, j) in enumerate(pairs(m)):
                        if not (mask >> e & 1):
                            continue
                        x, y = [(1,0), (0,1), (2,-1), (-2,3)][(e+pattern)%4]
                        u, v, z = ((i,j,x) if bits >> e & 1 else (j,i,y))
                        src.discard(v)
                        value = (Fraction(1,z) if x*y else Fraction(int(z == 0)))
                        hidden[u,v] = value
                        require(z*value == int(x*y != 0), e, bits, x, y)
                        # Decode only from the realized losses and query, not bits.
                        # Zero weight on a one-sided question encodes tested direction.
                        deduced = bool(hidden.get((i,j),0)) if value else bool(x)
                        require(deduced == bool(bits >> e & 1), m, e, pattern)
                    # Every source may independently change its singleton
                    # while retaining every coefficient of every double probe.
                    for r in src:
                        for i, j in permutations(range(m), 2):
                            h = hidden.get((i,j),0)
                            a_i, a_j = 1+int(i == r), 1+int(j == r)
                            new_h = h + int(i == r)
                            require(1-h == a_i-new_h*a_j, i, j, r)
                        changed_sources += 1
                    scenarios += 1
    return dict(first_probe_scenarios=scenarios, invisible_source_changes=changed_sources)


def main():
    check_design()
    rows = run_game_checks()
    return dict(game=rows, designs_through=150, tight_runs=check_tight_examples(rows),
                **check_models(), **check_reduction())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    opts = parser.parse_args()
    report = json.dumps(main(), indent=2) + "\n"
    print(report)
    if opts.out:
        opts.out.write_text(report, encoding="utf-8")
