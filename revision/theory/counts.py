"""Exact class counts. Only the standard library is needed."""

from functools import lru_cache
from math import comb, perm


def _check(n: int, t: int, k: int) -> None:
    if any(type(x) is not int for x in (n, t, k)) or not 0 <= t <= n or k < 0:
        raise ValueError("Require integers 0 <= t <= n and k >= 0")


def _word_rows(t: int, cap: int):
    """Count restricted Prüfer words of lengths 0..t+cap-1.

    For word length l, row[j] counts partitions into j unlabelled blocks of
    size >= 2 and leftover positions coloured with any of t+1 named symbols.
    """
    if not 0 <= cap < t:
        raise ValueError("Require 0 <= cap < t")
    prev2 = [0] * (cap + 1)
    prev = [1] + [0] * cap
    yield prev
    for length in range(1, t + cap):
        row = [(t + 1 + j) * prev[j] for j in range(cap + 1)]
        for j in range(1, min(length // 2, cap) + 1):
            row[j] += (length - 1) * prev2[j - 1]
        yield row
        prev2, prev = prev, row


@lru_cache(maxsize=128)
def skeleton_counts(t: int, cap: int) -> tuple[int, ...]:
    """Number of skeletons for 0..cap nonterminal branch vertices."""
    return tuple(row[length - t + 1] for length, row in enumerate(_word_rows(t, cap))
                 if length >= t - 1)


def coverage_count(symbols: int, missing: int, places: int) -> int:
    """Strings of given length over the alphabet containing all missing symbols."""
    if places < missing:
        return 0
    return sum((-1)**i * comb(missing, i) * (symbols - i)**places
               for i in range(missing + 1))


def ordered_count(h: int, t: int, j: int, s: int) -> int:
    """Ordered assignments of exactly s out of h hidden fields to the skeleton."""
    return perm(h, s) * comb(s + t - 1, t + j - 1)


@lru_cache(maxsize=256)
def _segments(t: int, h: int, paired: bool) -> tuple[tuple[int, int], ...]:
    """Pairs (skeleton count, decoration count) indexed by branch count."""
    result = []
    for j, number in enumerate(skeleton_counts(t, min(h, t - 1))):
        if paired:
            assignments = sum(ordered_count(h, t, j, s) for s in range(j, h + 1))
        else:
            assignments = coverage_count(t + j + 1, j, h)
        result.append((number, assignments))
    return tuple(result)


def count_states(n: int, t: int, k: int) -> int:
    """Exact minimum state count for n fields, a fixed t-target set and budget k."""
    _check(n, t, k)
    if t == 0 or k == 0:
        return 1
    return sum(a * b for a, b in _segments(t, n - t, k >= 2))


def min_bits(n: int, t: int, k: int) -> int:
    """Worst-case fixed-width state bits, excluding the shared schema and values."""
    return (count_states(n, t, k) - 1).bit_length()
