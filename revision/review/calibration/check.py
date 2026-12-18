"""Independent exact audit. No calls to engine or third-party libraries.

Run from the repository root with python -B review/calibration/check.py.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from random import Random
import json


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def mask_where(n, predicate):
    return sum(1 << i for i in range(n) if predicate(i))


def mix(y, d, bits):
    return tuple(v if bits >> i & 1 else y[i] for i, v in enumerate(d))


def read(tape, deleted):
    return next(((i, value) for i, value in enumerate(tape)
                 if value and not (deleted >> i & 1)), None)


def prefix(tape, k):
    # Index 0 is newest. Include NONE, the (k+1)-st write and all newer cells.
    r = k + 1
    for i, value in enumerate(tape):
        r -= int(bool(value))
        if r == 0:
            return (1 << (i + 1)) - 1
    return (1 << len(tape)) - 1


def temporal(n_max=4):
    cases = certs = assignments = 0
    for n in range(1, n_max + 1):
        words = list(product(range(3), repeat=n))  # NONE, A, B
        masks = list(range(1 << n))
        full = masks[-1]
        for k in range(n + 1):
            deletions = [b for b in masks if b.bit_count() <= k]
            views = {w: tuple(read(w, b) for b in deletions) for w in words}
            flags = {w: prefix(w, k) for w in words}
            for y in words:
                # For every hybrid y and any possible set of unasked low positions,
                # enumerate ALL completions. Exactly the supersets of the
                # critical positions (among low cells) are sufficient certificates.
                for unknown in masks:
                    safe = True
                    indices = [i for i in range(n) if unknown >> i & 1]
                    for repl in product(range(3), repeat=len(indices)):
                        w = list(y)
                        for i, value in zip(indices, repl):
                            w[i] = value
                        assignments += 1
                        if views[tuple(w)] != views[y]:
                            safe = False
                    assert safe == (not (flags[y] & unknown))
                    certs += 1
                for d in words:
                    errors = mask_where(n, lambda j: y[j] != d[j])
                    critical = flags[y] & errors
                    bad = {p: views[mix(y, d, p)] != views[y] for p in submasks(errors)}
                    # Low score is 0, high score 1, threshold 0. Score -1 encodes -inf.
                    for high in masks:
                        h = high & errors
                        any_failure = any(bad[p] for p in submasks(h))
                        direct = 1 if any_failure else (0 if any(bad.values()) else -1)
                        closed = 1 if critical & h else (0 if critical else -1)
                        assert direct == closed
                        assert bad[h] == any_failure
                        hybrid = mix(y, d, h)
                        # A real scan can only see d on trusted cells and y on others.
                        active = asked = 0
                        for i in range(n):
                            if high >> i & 1:
                                label = d[i]
                            else:
                                asked |= 1 << i
                                label = y[i]
                            active += bool(label)
                            if active > k:
                                break
                        assert asked == (flags[hybrid] & ~high)
                        if not bad[h]:
                            assert flags[hybrid] == flags[y]
                            assert asked.bit_count() <= flags[y].bit_count()
                        cases += 1
    return dict(max_length=n_max, alphabet="NONE,A,B", cases=cases,
                certificates=certs, completions=assignments)


def rank_check():
    # -1 represents no harm, 3 the infinity appended to the calibration scores.
    # Every item is the test item once. Ties are intentionally common.
    total = 0
    for size in range(2, 10):
        for xs in combinations_with_replacement((-1, 0, 1, 2), size):
            for rank in range(1, size + 1):
                failures = sum(x > (xs[:i] + xs[i + 1:] + (3,))[rank - 1]
                               for i, x in enumerate(xs))
                assert failures <= size - rank
                total += 1
    return total


def solve(rows):
    result = []
    for c, a in rows:
        result.append(c + sum(w * x for w, x in zip(a, result)))
    return tuple(result)


def affine(trials=128, seed=9107):
    # Independent enumeration of support coefficients by Boolean finite differences
    # and of exact direct effects by re-solving the original equations.
    rng = Random(seed)
    supports = tests = 0
    zeroed = 0
    for trial in range(trials):
        n = 2 + trial % 4
        def q():
            return Q(rng.randrange(-2, 3), rng.randrange(1, 4))
        def row(j):
            return q(), tuple(q() if rng.randrange(3) else Q() for _ in range(j))
        y = tuple(row(i) for i in range(n))
        d = tuple(row(i) for i in range(n))
        u = tuple(row(i) for i in range(n))
        score = [rng.randrange(4) for _ in range(n)]
        base = solve(y)
        H = []
        for i, (c, a) in enumerate(y):
            perturbed = list(y)
            perturbed[i] = c + 1, a
            H.append(tuple(x - z for x, z in zip(solve(perturbed), base)))
        table = {}
        diff = {}
        for steps in product(range(3), repeat=n):
            # 0 unaltered, 1 private draft, 2 public replacement.
            v = [j for j, role in enumerate(steps) if role == 1]
            if any(y[i] == d[i] for i in v):
                continue
            p = mask_where(n, lambda i: steps[i] == 1)
            a = mask_where(n, lambda i: steps[i] == 2)
            actual = mix(mix(y, d, p), u, a)
            delta = solve(actual)[-1] - solve(mix(y, u, a))[-1]
            diff[p, a] = delta
            if not p:
                continue
            chain = Q(1)
            prev = None
            for i, role in enumerate(steps):
                if not role:
                    continue
                c, terms = actual[i]
                if prev is None:
                    chain *= c + sum(w * x for w, x in zip(terms, base)) - base[i]
                else:
                    chain *= sum((w - w0) * t for w, w0, t in zip(terms, y[i][1], H[prev]))
                prev = i
            chain *= H[prev][-1]
            table[p, a] = chain, min(score[j] for j in v)
        for (p, a), (chain, _) in table.items():
            coeff = sum((-1)**((p ^ pp).bit_count() + (a ^ aa).bit_count()) * diff[pp, aa]
                        for pp in submasks(p) for aa in submasks(a))
            assert chain == coeff, (trial, p, a, chain, coeff)
            supports += 1
            zeroed += bool(chain and not diff[p, a])
        for budget in range(n + 1):
            feasible = [z for z in table if z[1].bit_count() <= budget]
            brute = max((table[z][1] for z in feasible if diff[z]), default=-1)
            paths = max((table[z][1] for z in feasible if table[z][0]), default=-1)
            assert brute == paths
            if paths >= 0:
                best = min((z for z in feasible if table[z][1] == paths and table[z][0]),
                           key=lambda z: (z[0] | z[1]).bit_count())
                assert diff[best] == table[best][0]
            tests += 1
    return dict(trials=trials, seed=seed, supports=supports, budgets=tests,
                nonzero_terms_cancelled_on_direct_replay=zeroed)


def pitfalls():
    # All threshold-only residuals safe, arbitrary partial correction unsafe.
    y = ((1, ()), (0, (0,)))
    d = ((0, ()), (0, (1,)))
    assert [solve(mix(y, d, p))[-1] for p in (0, 1, 3, 2)] == [0, 0, 0, 1]
    # Replaying the one-pass max-bottleneck/shortest-tie path SBJZ fails.
    # A private activation on k=0 and a second one on k=1 reach J.
    def events(on):
        s = int("S" in on)
        b = s - 1 if "B" in on else 0
        a = int(all(i in on for i in "123"))
        j = b + a if "J" in on else 0
        return j if "Z" in on else 0
    assert [events(on) for on in ("SBJZ", "123JZ", "BJZ")] == [0, 1, -1]
    # Pin-0/pin-1 with release x_2=x_1. Confirming only x_2 can require a follow-up.
    for x in (0, 1):
        assert solve(((x, ()), (0, (0,))))[-1] == 0
        assert solve(((x, ()), (0, (1,))))[-1] == x
    # If equal timestamps and equal tags are permitted, distinct writes alias.
    assert read((1, 1), 0) != read((0, 1), 0)
    tag_only = lambda tape: next((v for v in tape if v), None)
    assert tag_only((1, 1)) == tag_only((0, 1))
    # A trusted false NONE can cause *more* questions on a failing dialogue.
    assert (prefix((0, 0, 0), 0) & ~1).bit_count() > prefix((1, 0, 0), 0).bit_count()
    return "ok"


if __name__ == "__main__":
    print(json.dumps(dict(counterexamples=pitfalls(), rank_cases=rank_check(),
                          affine=affine(), temporal=temporal()),
                     ensure_ascii=False, indent=2))
