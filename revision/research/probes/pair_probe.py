"""Target-only response recovery for at most two simultaneous assignments.

Inputs are numbered 0..m-1. The single target is not one of these fields.
Queries start from the same baseline and return *shifts*. A specified zero
cuts the incoming links, so never drop zero-valued assignments.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Callable, Mapping

if __package__:
    from .game import Game, pairs
else:
    from game import Game, pairs

Scalar = int | Fraction


def exact(v):
    if type(v) not in (int, Fraction):
        raise ValueError("exact integer or Fraction required")
    return Fraction(v)


@dataclass(frozen=True)
class Model:
    singles: tuple[Fraction, ...]
    losses: tuple[tuple[Fraction, ...], ...]
    singleton_calls: int
    pair_scans: int
    comparisons: int

    @property
    def calls(self):
        return self.singleton_calls + self.pair_scans + self.comparisons

    def apply(self, command: Mapping[int, Scalar]):
        if not isinstance(command, Mapping) or len(command) > 2:
            raise ValueError("expected a mapping of at most two inputs")
        if any(type(i) is not int or not 0 <= i < len(self.singles) for i in command):
            raise ValueError("out-of-range field")
        return sum((self.singles[i]-sum(self.losses[i][j] for j in command))*exact(v)
                   for i, v in command.items())


def blocks(vertices):
    """Cover every pair exactly once by cliques of size <=6, without materializing a design."""
    if len(vertices) < 2:
        return
    if len(vertices) <= 6:
        yield vertices
        return
    groups = [vertices[i::6] for i in range(6)]
    q = len(groups[0])
    while gcd(q, 6) != 1:
        q += 1
    for x in range(q):
        for y in range(q):
            block = []
            for r, group in enumerate(groups):
                p = x if r == 5 else (y+r*x) % q
                if p < len(group):
                    block.append(group[p])
            if len(block) > 1:
                yield tuple(block)
    for group in groups:
        yield from blocks(group)


@lru_cache(maxsize=256)
def _strategy(n, support):
    # Keep only states along the chosen optimal policy, not the full game.
    g = Game(n, support)
    g.solve(g.initial)
    reachable = {}
    pending = [g.initial]
    while pending:
        state = pending.pop()
        e = g.solve(state)[2]
        if e is None:
            continue
        reachable[state] = e
        pos = state & g.filters[e]
        pending.extend([pos, state ^ pos])
    return g.bits, g.filters, reachable


def learn(m: int, oracle: Callable[[dict[int, int]], Scalar], *, singles=None):
    """Return the response table. Never read hidden edges, order or extra outputs.

    Optional exact singleton responses must belong to the same system.
    The function assumes an exact, deterministic, acyclic linear model.
    For <=6 nonzero singleton responses, use the exact optimal orientation
    algorithm. On larger supports the polynomial blocks are not claimed optimal.
    """
    if type(m) is not int or m < 0:
        raise ValueError("m must be a nonnegative integer")
    if singles is None:
        a = tuple(exact(oracle({i: 1})) for i in range(m))
        a_calls = m
    else:
        a = tuple(exact(v) for v in singles)
        if len(a) != m:
            raise ValueError("one singleton response per input required")
        a_calls = 0
    loss = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    scans = comparisons = 0
    active = tuple(i for i in range(m) if a[i])
    for i in range(m):
        if not a[i]:
            for j in active:
                loss[i][j] = a[j]-exact(oracle({i: 1, j: 1}))
                scans += 1
    for group in blocks(active):
        n = len(group)
        support = 0
        residues = {}
        for e, (p, q) in enumerate(pairs(n)):
            i, j = group[p], group[q]
            residue = a[i]+a[j]-exact(oracle({i: 1, j: 1}))
            scans += 1
            if not residue:
                continue
            support |= 1 << e
            residues[e] = residue
        if not support:
            continue
        bits, filters, strategy = _strategy(n, support)
        state = (1 << len(bits)) - 1
        while state in strategy:
            e = strategy[state]
            p, q = pairs(n)[e]
            i, j = group[p], group[q]
            diff = a[i] - exact(oracle({i: 1, j: 0}))
            comparisons += 1
            if diff not in (0, residues[e]):
                raise ArithmeticError("inconsistent oracle, singleton data or model")
            state &= filters[e] if diff else ~filters[e]
        assignment = bits[state.bit_length()-1]
        for e, value in residues.items():
            p, q = pairs(n)[e]
            i, j = group[p], group[q]
            if assignment >> e & 1:
                loss[i][j] = value
            else:
                loss[j][i] = value
    return Model(a, tuple(tuple(row) for row in loss), a_calls, scans, comparisons)
