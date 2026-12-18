"""Sharp bounds for a covering antichain of nonempty evidence groups.

Page identifiers are 0..n-1. Pass exact=True if the shortest group has
exactly s pages. Otherwise s is merely a lower bound on every group's size.
"""

from fractions import Fraction


def feasible(n, xset, qset, s=1, *, exact=False):
    """Does some group fit in xset while every group intersects qset?"""
    if type(n) is not int or type(s) is not int or not 1 <= s <= n or type(exact) is not bool:
        raise ValueError("require integers 1 <= s <= n and a Boolean exact flag")
    xset, qset = set(xset), set(qset)
    if any(type(i) is not int or not 0 <= i < n for i in xset | qset):
        raise ValueError("page outside 0..n-1")
    if len(xset) < s or not xset & qset:
        return False
    if n > 1 and s == 1 and len(qset) == 1:
        return not exact and len(xset) >= 2
    return True


def _candidates(a, b, s, exact):
    """Yield (upper bound for h_A, lower bound for h_B, size, page)."""
    n = len(a)
    if n == 1:
        yield a[0], b[0], 1, 0
        return
    if s == 1:
        second_last = sorted(b)[-2]  # order statistic with multiplicity
        for i in range(n):
            yield a[i], min(b[i], second_last), 1, i
        if exact:
            return
        s = 2
    cutoff = sorted(a)[s - 1]
    for i in range(n):
        yield max(a[i], cutoff), b[i], s, i


def _witness(a, size, i):
    u = frozenset(range(len(a)))
    if size == len(u):
        return (u,)
    if size == 1:
        return (frozenset([i]), u - {i})
    others = sorted((j for j in range(len(a)) if j != i), key=a.__getitem__)
    group = frozenset([i, *others[:size - 1]])
    return group, u - {others[0]}


def reciprocal(rank):
    return Fraction(1, rank)


def upper(a, b, s=1, utility=reciprocal, *, exact=False):
    """Return maximum utility difference and a covering antichain attaining it.

    Input ranks are positive integer sequences. Use an explicit terminal rank
    and supply a utility mapping that rank to zero if missing pages cost zero.
    """
    if (len(a) != len(b) or type(s) is not int or not 1 <= s <= len(a)
            or type(exact) is not bool):
        raise ValueError("require matching nonempty ranks, valid size and Boolean exact flag")
    if any(type(x) is not int or x <= 0 for ranks in (a, b) for x in ranks):
        raise ValueError("positive integer ranks required")
    levels = sorted(set(a) | set(b))
    score = {r: utility(r) for r in levels}
    if any(not (score[r] >= score[t]) for r, t in zip(levels, levels[1:])):
        raise ValueError("utility must be nonincreasing")
    value, size, page = max((score[x] - score[y], d, i)
                            for x, y, d, i in _candidates(a, b, s, exact))
    return value, _witness(a, size, page)


def interval(a, b, s=1, utility=reciprocal, *, exact=False):
    """Sharp lower and upper endpoints. Intermediate scores need not be feasible."""
    return (-upper(b, a, s, utility, exact=exact)[0],
            upper(a, b, s, utility, exact=exact)[0])
