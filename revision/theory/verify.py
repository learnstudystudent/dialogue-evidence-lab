"""Cross-check counts and rank/unrank without using the operational engine.

Run from the project root with python -B -m theory.verify
"""

import json
from math import comb, factorial
from random import Random

from .codec import rank_state, unrank_state
from .counts import count_states, min_bits


def require(ok, *facts):
    if not ok:
        raise AssertionError(facts)


def independent_counts(t, h):
    """Prüfer words of uncontracted forests, then binomial inversion.

    slots[r] counts cores with r occupied unnamed, nonempty chains. An ordered
    assignment of s active hidden labels to these chains has s! times the
    number of positive compositions of s into r parts possibilities. For a
    single edit use onto functions instead of ordered assignments.
    """
    if t == 0:
        return 1, 1
    slots = []
    single = paired = 0
    for s in range(h + 1):
        vertices = t + s + 1
        active = sum((-1)**i * comb(s, i) * (vertices - i)**(vertices - 2)
                     for i in range(s + 1))
        paired += comb(h, s) * active
        unlabelled, remainder = divmod(active, factorial(s))
        require(not remainder, t, h, s)
        slots.append(unlabelled - sum(comb(s - 1, r - 1) * slots[r] for r in range(1, s)))
        require(slots[s] >= 0, t, h, s, slots)
        # One extra unrestricted slot absorbs the inactive hidden labels.
        ways = sum((-1)**i * comb(s, i) * (s + 1 - i)**h for i in range(s + 1))
        single += slots[s] * ways
    return single, paired


def audit():
    result = dict(count_pairs=0, exhaustive_indices=0, sampled_indices=0, invalid_inputs=0)
    for n in range(33):
        for t in range(n + 1):
            expected = independent_counts(t, n - t)
            actual = (count_states(n, t, 1), count_states(n, t, 2))
            require(expected == actual, n, t, expected, actual)
            require((actual[0] < actual[1]) == (t > 0 and n - t >= 2), n, t)
            require(count_states(n, t, 0) == 1 and count_states(n, t, n + 2) == actual[1], n, t)
            result["count_pairs"] += 1

    rng = Random(13802)
    for n in [*range(7), 7, 8, 15, 23, 31, 101]:
        fields = [f"字段{i}" for i in range(n)]
        for t in range(n + 1) if n <= 8 else (1, 2, 5, n // 2, n - 1, n):
            targets = rng.sample(fields, t)
            for k in (1, 2):
                count = count_states(n, t, k)
                bits = min_bits(n, t, k)
                require(count <= 2**bits and (bits == 0 or 2**(bits - 1) < count), n, t, k)
                if n <= 6:
                    probes = range(count)
                    result["exhaustive_indices"] += len(probes)
                else:
                    probes = [0, count - 1] + [rng.randrange(count) for _ in range(18)]
                    result["sampled_indices"] += len(probes)
                for i in probes:
                    signature = unrank_state(fields, targets, k, i)
                    rank = rank_state(reversed(fields), reversed(targets), k, signature)
                    require(rank == i, n, t, k, i, signature, rank)

    for fn, args in [
        (unrank_state, (["a"], ["a"], 1, 1)),
        (unrank_state, (["a"], ["a"], 1, -1)),
        (unrank_state, (["a"], ["a"], 1, False)),
        (rank_state, (["a"], ["a"], 1, ())),
        (rank_state, (["a"], ["a"], 1, (("a", ("a", "b")),))),
        (rank_state, (["a", "b"], ["a"], 2, (("a", ("b", "a")),))),
        (rank_state, (["a", "b"], ["a", "b"], 1,
                      (("a", ("a", "b")), ("b", ("a", "b"))))),
        (rank_state, (["a", "b", "c", "x", "y"], ["a", "b", "c"], 1,
                      (("a", ("a", "x")), ("b", ("b", "x", "y")), ("c", ("c", "y"))))),
    ]:
        try:
            fn(*args)
        except ValueError:
            result["invalid_inputs"] += 1
        else:
            raise AssertionError(args)
    return result


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
