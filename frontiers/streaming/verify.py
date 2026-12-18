"""Independent tiny exhaustive test; no upstream data or graph library needed."""
from itertools import product
from collections import Counter

from display import Display, ONLINE, replay, audit, conflicts, minimum_cover


def observations(times, phrases):
    return tuple((t, tuple(words), i == len(times) - 1)
                 for i, (t, words) in enumerate(zip(times, phrases)))


def timeline(trace, fast, slow):
    """Independent specification using raw text slices, not Word/Frame IDs.

    At each integer tick enumerate every length of the displayed prefix,
    including voluntary retractions while the input stays unchanged.
    """
    end = trace[-1][0]
    events = {t: words for t, words, _ in trace}
    previous, active, next_bit = (), {}, 1
    options = []
    for t in range(end + 1):
        words = events.get(t, previous)
        current = {}
        for k in range(1, len(words) + 1):
            prefix = words[:k]
            if prefix in active:
                current[prefix] = active[prefix]
            else:
                changed = k <= len(previous) and words[:k-1] == previous[:k-1]
                current[prefix] = (t, next_bit if changed else 0)
                next_bit <<= 1
        choices = {}
        for k in range(len(words) + 1):
            if t == end and k != len(words):
                continue
            if any(t - birth >= slow and len(prefix) > k
                   for prefix, (birth, _) in current.items()):
                continue
            early, late = 0, 0
            if t != end:
                for prefix, (birth, bit) in current.items():
                    if bit and t < birth + slow and len(prefix) <= k:
                        early |= bit
                    if not bit and t == birth + fast and len(prefix) > k:
                        late += 1
            choices[words[:k]] = early, late
        options.append(choices)
        active, previous = current, words
    return options


def removed(old, new):
    # Set difference on exact raw prefixes, including identical suffix tokens.
    return sum(old[:j] != new[:j] for j in range(1, len(old) + 1))


def all_scores(options):
    """Full traversal of the display schedule tree, with no pruning by score."""
    unique, count = set(), 0

    def visit(t, last, early, late, erasures):
        nonlocal count
        if t == len(options):
            count += 1
            unique.add((early.bit_count(), late, erasures))
            return
        for shown, (mask, misses) in options[t].items():
            visit(t + 1, shown, early | mask, late + misses, erasures + removed(last, shown))

    visit(0, (), 0, 0, 0)
    return unique, count


def independent_score(options, frames):
    views = {f.t: tuple(w.text for w in f.live[:f.shown]) for f in frames}
    last = ()
    early = late = erased = 0
    for t, legal in enumerate(options):
        text = views.get(t, last)
        mask, misses = legal[text]
        early |= mask
        late += misses
        erased += removed(last, text)
        last = text
    return early.bit_count(), late, erased


def check(trace, fast, slow, counts):
    options = timeline(trace, fast, slow)
    scores, n = all_scores(options)
    counts["traces"] += 1
    counts["schedules"] += n
    opt = min((e + m, r) for e, m, r in scores)
    counts["traces_with_conflicts"] += opt[0] > 0
    graph = conflicts(replay(trace, Display("immediate", fast, slow)), fast, slow)
    assert graph.forced_erasures == min(r for e, m, r in scores)

    def evaluate(policy, misses=None):
        c = Display(policy, fast, slow, offline_misses=misses)
        frames = replay(trace, c)
        data = audit(frames, fast, slow)
        assert data["hard"] == 0
        s = independent_score(options, frames)
        assert s == (data["early"], data["late"], data["erasures"])
        assert s in scores
        if policy == "matching":
            assert s[0] + s[1] <= 2 * len(c.matching) <= 2 * opt[0]
            assert len(c.matching) == len({x for x, _ in c.matching})
            assert len(c.matching) == len({y for _, y in c.matching})
            assert all((("early", x), y) in graph.edges for x, y in c.matching)
        return s

    for policy in ONLINE:
        e, m, r = evaluate(policy)
        if policy == "guard":
            assert (e, m) == (0, min(l for a, l, _ in scores if a == 0))
        if policy == "deadline":
            assert (e, m) == (min(a for a, l, _ in scores if l == 0), 0)
    misses, cost = minimum_cover(graph)
    e, m, r = evaluate("offline", misses)
    assert (e + m, r) == opt
    assert cost == opt[0] * (graph.revoked + 1) + opt[1]
    for a, b, c in ((1, 2, 3), (3, 1, 0), (2, 5, 1)):
        misses, cost = minimum_cover(graph, a, b, c)
        e, m, r = evaluate("offline", misses)
        assert cost == a * e + b * m + c * r
        assert cost == min(a * x + b * y + c * z for x, y, z in scores)
        counts["weighted_checks"] += 1


def fork():
    # Two identical histories through 220 ms, requiring different choices.
    short = observations((0, 10, 20, 250), ("x", "ay", "abx", "abx"))
    long = observations((0, 10, 20, 230, 500), ("x", "ay", "abx", "abxpq", "abxpq"))
    selected = []
    for stream in (short, long):
        graph = conflicts(replay(stream, Display("immediate", 200, 600)), 200, 600)
        misses, _ = minimum_cover(graph)
        plan = replay(stream, Display("offline", 200, 600, offline_misses=misses))
        selected.append((audit(plan, 200, 600)["violations"],
                         next(f.shown for f in plan if f.t == 220)))
    assert selected == [(1, 0), (2, 3)]
    for policy in ONLINE:
        a, b = ([f for f in replay(s, Display(policy, 200, 600)) if f.t <= 220]
                for s in (short, long))
        assert a == b


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions enabled")
    counts = Counter()
    # Empty inputs, returns, repeated words, replacement at depths 1 and 2.
    phrases = ("", "x", "a", "ay", "abx", "axa", "xx")
    for sequence in product(phrases, repeat=4):
        for times, fast, slow in (((0, 1, 2, 4), 1, 3),
                                  ((0, 1, 3, 5), 2, 4),
                                  ((0, 1, 2, 3), 0, 2)):
            check(observations(times, sequence), fast, slow, counts)
    fork()
    print("verified", dict(counts), "and the common-history fork")


if __name__ == "__main__":
    main()
