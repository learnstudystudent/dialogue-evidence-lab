"""Enumerative codec for projected one-turn signatures.

Shared externally: sorted names, target set, k, and baseline values. Ranks use
the full interval 0..count_states(n,t,k)-1. This is a reference codec for small
schemas; it builds explicit paths and a triangular table of big integers.
"""

from collections.abc import Iterable
from itertools import combinations
from math import comb, perm

from .counts import _check, _segments, _word_rows, count_states, coverage_count, ordered_count

Signature = tuple[tuple[str, tuple[str, ...]], ...]


def _schema(fields: Iterable[str], targets: Iterable[str], k: int):
    def names(it):
        if isinstance(it, (str, bytes)) or not isinstance(it, Iterable):
            raise ValueError("expected a collection of names")
        items = list(it)
        if (any(type(x) is not str or not x for x in items)
                or len(set(items)) != len(items)):
            raise ValueError("invalid or repeated name")
        return sorted(items)

    fields, targets = names(fields), names(targets)
    _check(len(fields), len(targets), k)
    if set(targets) - set(fields):
        raise ValueError("unknown target")
    return targets, sorted(set(fields) - set(targets))


def _skeleton(targets, hidden, k, signature):
    """Turn a laminar family of descendant sets into a canonical Prüfer word."""
    t = len(targets)
    seen_by = {x: set() for x in targets + hidden}
    if (not isinstance(signature, tuple) or len(signature) != t
            or any(not isinstance(row, tuple) or len(row) != 2 for row in signature)):
        raise ValueError("invalid signature")
    paths = dict(signature)
    for target, (key, path) in zip(targets, signature):
        if (key != target or not isinstance(path, tuple) or target not in path
                or len(set(path)) != len(path) or set(path) - seen_by.keys()):
            raise ValueError("unknown, duplicate or missing field")
        for x in path:
            seen_by[x].add(target)
    cluster = {x: frozenset(s) for x, s in seen_by.items() if s}
    blocks = set(cluster.values())
    if any(a & b and not (a <= b or b <= a) for a, b in combinations(blocks, 2)):
        raise ValueError("descendant sets must be nested or disjoint")
    numbers = {cluster[x]: i for i, x in enumerate(targets, 1)}
    if len(numbers) != t:
        raise ValueError("duplicate target block")
    numbers[None] = 0
    graph = {a: set() for a in blocks}
    graph[None] = set()
    for a in blocks:
        parent = min((b for b in blocks if a < b), key=len, default=None)
        graph[a].add(parent)
        graph[parent].add(a)
    if any(len(graph[a]) < 3 for a in blocks - numbers.keys()):
        raise ValueError("invalid nonterminal branch")
    word = []
    while len(graph) > 2:
        # Every nonterminal vertex starts with degree >= 3, hence acquires
        # its canonical number before it can be a leaf.
        leaf = min((a for a in graph if len(graph[a]) == 1), key=numbers.get)
        parent = graph.pop(leaf).pop()
        graph[parent].remove(leaf)
        word.append(numbers.setdefault(parent, len(numbers)))
    slots = [[] for _ in range(len(blocks) + 1)]
    for x in hidden:
        slots[numbers[cluster.get(x)]].append(x)
    if k >= 2:
        for a in blocks:
            slots[numbers[a]].sort(key=paths[min(a)].index)
    return word, slots


def _word_rank(t, j, word):
    """Delete the last symbol or its entire doubleton class."""
    rows = list(_word_rows(t, j))
    rank = 0
    while word:
        x = word.pop()
        if x <= t or word.count(x) > 1:
            rank += x * rows[len(word)][j]
        else:
            pos = word.index(x)
            rank += ((t + 1 + j) * rows[len(word)][j]
                     + pos * rows[len(word) - 1][j - 1])
            word.pop(pos)
            word = [v - (v > x) for v in word]
            j -= 1
    return rank


def _word_unrank(t, j, rank):
    rows = list(_word_rows(t, j))
    length = t + j - 1
    stack = []
    while length:
        radix = rows[length - 1][j]
        cut = (t + 1 + j) * radix
        if rank < cut:
            value, rank = divmod(rank, radix)
            stack.append((value, None))
            length -= 1
        else:
            pos, rank = divmod(rank - cut, rows[length - 2][j - 1])
            stack.append((None, pos))
            length -= 2
            j -= 1
    word = []
    for value, pos in reversed(stack):
        if pos is not None:
            value = max([t] + word[:pos]) + 1
            word = [v + (v >= value) for v in word]
            word.insert(pos, value)
        word.append(value)
    return word


def _parents(word):
    """Decode standard Prüfer code and orient the tree from artificial root 0."""
    graph = [set() for _ in range(len(word) + 2)]
    degree = [1] * len(graph)
    for x in word:
        degree[x] += 1
    for x in word:
        leaf = degree.index(1)
        graph[x].add(leaf)
        graph[leaf].add(x)
        degree[x] -= 1
        degree[leaf] = 0
    a, b = [i for i, d in enumerate(degree) if d == 1]
    graph[a].add(b)
    graph[b].add(a)
    parents = [None] * len(graph)
    pending = [0]
    while pending:
        x = pending.pop()
        for child in graph[x] - {parents[x]}:
            parents[child] = x
            pending.append(child)
    return parents


def _single(t, hidden, j, *, slots=None, rank=0):
    """Rank or unrank a covering function, one hidden field at a time."""
    encoding = slots is not None
    if encoding:
        lookup = {x: i for i, group in enumerate(slots) for x in group}
    else:
        slots = [[] for _ in range(t + j + 1)]
    missing = set(range(t + 1, t + j + 1))
    for pos, x in enumerate(hidden):
        left = len(hidden) - pos - 1
        for i in range(len(slots)):
            if encoding and i == lookup[x]:
                break
            count = coverage_count(len(slots), len(missing) - (i in missing), left)
            if encoding:
                rank += count
            elif rank < count:
                slots[i].append(x)
                break
            else:
                rank -= count
        missing.discard(i)
    return rank if encoding else slots


def _ordered(t, hidden, j, *, slots=None, rank=0):
    """Rank or unrank by used count, weak composition, then partial permutation."""
    h = len(hidden)
    encoding = slots is not None
    if encoding:
        flat = [x for group in slots[1:] for x in group]
    for s in range(j, h + 1):
        if encoding and len(flat) == s:
            break
        count = ordered_count(h, t, j, s)
        if encoding:
            rank += count
        elif rank < count:
            break
        else:
            rank -= count
    if encoding:
        composition_rank = perm_rank = 0
    else:
        composition_rank, perm_rank = divmod(rank, perm(h, s))
        flat = []
    remaining = s - j
    sizes = []
    for i in range(1, t + j):
        tail = t + j - i
        for q in range(remaining + 1):
            if encoding and q + (i > t) == len(slots[i]):
                break
            count = comb(remaining - q + tail - 1, tail - 1)
            if encoding:
                composition_rank += count
            elif composition_rank < count:
                break
            else:
                composition_rank -= count
        sizes.append(q + (i > t))
        remaining -= q
    sizes.append(remaining + (j > 0))
    pool = hidden.copy()
    for i in range(s):
        weight = perm(h - i - 1, s - i - 1)
        if encoding:
            digit = pool.index(flat[i])
            perm_rank += digit * weight
            pool.pop(digit)
        else:
            digit, perm_rank = divmod(perm_rank, weight)
            flat.append(pool.pop(digit))
    if encoding:
        return rank + composition_rank * perm(h, s) + perm_rank
    slots = [pool]
    for size in sizes:
        slots.append(flat[:size])
        flat = flat[size:]
    return slots


def _decode(targets, hidden, k, index):
    t, h = len(targets), len(hidden)
    if t == 0 or k == 0:
        return ()
    for j, (structures, assignments) in enumerate(_segments(t, h, k >= 2)):
        if index < structures * assignments:
            break
        index -= structures * assignments
    word_rank, decoration_rank = divmod(index, assignments)
    parents = _parents(_word_unrank(t, j, word_rank))
    slots = (_single if k == 1 else _ordered)(t, hidden, j, rank=decoration_rank)
    result = []
    for i, target in enumerate(targets, 1):
        path = []
        while i:
            if i <= t:
                path.append(targets[i - 1])
            path.extend(slots[i])
            i = parents[i]
        result.append((target, tuple(sorted(path) if k == 1 else path)))
    return tuple(result)


def rank_state(fields: Iterable[str], targets: Iterable[str], k: int, signature: Signature) -> int:
    """Compute a dense zero-based index. Reject impossible/noncanonical signatures."""
    targets, hidden = _schema(fields, targets, k)
    t, h = len(targets), len(hidden)
    index = 0
    if t and k:
        try:
            word, slots = _skeleton(targets, hidden, k, signature)
        except (TypeError, KeyError, IndexError) as exc:
            raise ValueError("invalid signature") from exc
        j = len(slots) - t - 1
        segments = _segments(t, h, k >= 2)
        index = sum(a * b for a, b in segments[:j])
        index += _word_rank(t, j, word) * segments[j][1]
        index += (_single if k == 1 else _ordered)(t, hidden, j, slots=slots)
    if _decode(targets, hidden, k, index) != signature:
        raise ValueError("signature inconsistent with schema or noncanonical")
    return index


def unrank_state(fields: Iterable[str], targets: Iterable[str], k: int, index: int) -> Signature:
    """Invert rank_state given the shared schema and edit budget."""
    targets, hidden = _schema(fields, targets, k)
    if type(index) is not int or not 0 <= index < count_states(
            len(targets) + len(hidden), len(targets), k):
        raise ValueError("index outside the state space")
    return _decode(targets, hidden, k, index)
