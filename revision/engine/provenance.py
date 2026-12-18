"""Canonical observable part of a persistent pin table on a known original DAG.

Valid for all combinations of common absolute overwrites at two distinct
levels per field, including the empty overwrite. No unpin, changing defaults,
restricted subsets, or unknown coefficients. Tables are hypotheses, not truth.
"""
from dataclasses import dataclass
from fractions import Fraction
from .linear import _mapping, _name, _order, _q, _validate


@dataclass(frozen=True)
class Profile:
    # Names also encode the reached set. A root is represented only by its
    # effective value, a non-root by its pin (None denotes a live equation).
    roots: tuple[tuple[str, Fraction], ...]
    nonroots: tuple[tuple[str, Fraction | None], ...]


def profile(values, parents, pins, targets):
    """Compare profiles only for identical values, parents and targets."""
    b, edges, target = _validate(values, parents, targets, 1)
    _order(b, edges)
    p = {_name(k): _q(v) for k, v in _mapping(pins).items()}
    if p.keys() - b.keys():
        raise ValueError("unknown pin")
    work = list(target)
    reached = set()
    roots, nonroots = [], []
    while work:
        j = work.pop()
        if j in reached:
            continue
        reached.add(j)
        if j not in edges:
            roots.append((j, p.get(j, b[j])))
        else:
            nonroots.append((j, p.get(j)))
            if j not in p:
                work.extend(edges[j])
    return Profile(tuple(sorted(roots)), tuple(sorted(nonroots)))
