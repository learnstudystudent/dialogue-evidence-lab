"""Two batches for a fixed hidden model, with pivots chosen independently.

The result is exact for every choice of pivots. Only the expected query count
uses independent random sampling. The scan and pivot batches are committed
together. A supplied sequence of pivot indices is for tests/reproducibility.
"""
from math import isqrt
from random import SystemRandom
from fractions import Fraction
from itertools import combinations

if __package__:
    from .pair_probe import Model, exact
else:
    from pair_probe import Model, exact


def learn_two_inputs(query_batch, *, first_pair=None):
    """Two-input optimum. Draw a uniform first probe unless supplied for testing."""
    choices = ((1,1), (1,0), (0,1))
    if first_pair is None:
        first_pair = SystemRandom().choice(choices)
    if first_pair not in choices:
        raise ValueError("choose (1,1), (1,0), or (0,1)")
    x,y = first_pair
    a,b,r = (exact(v) for v in query_batch([{0:1},{1:1},{0:x,1:y}]))
    d = x*a + y*b - r
    calls = 1
    if x and y and not d:
        left = right = Fraction(0)
    elif x and y:
        result, = query_batch([{0:1,1:0}])
        left = a-exact(result)
        right = d-left
        calls += 1
    elif d:
        left,right = x*d,y*d
    else:
        result, = query_batch([{0:y,1:x}])
        opposite = y*a+x*b-exact(result)
        left,right = y*opposite,x*opposite
        calls += 1
    if (left and right) or (left and not b) or (right and not a):
        raise ArithmeticError("inconsistent pair")
    return Model((a,b), ((Fraction(0),left),(right,Fraction(0))), 2, 1, calls-1)


def learn_pivots(m, query_batch, *, pivots=None):
    """query_batch takes an ordered list of commands, returning corresponding scalars."""
    if type(m) is not int or m < 0:
        raise ValueError("nonnegative integer required")
    if m == 0:
        return Model((), (), 0, 0, 0)
    if pivots is None:
        rng = SystemRandom()
        pivots = [rng.randrange(m) for _ in range(1+isqrt(m-1))]
    pivots = set(pivots)
    if any(type(v) is not int or not 0 <= v < m for v in pivots):
        raise ValueError("pivot out of range")
    pairs = list(combinations(range(m), 2))
    stars = [(i,j) for i,j in pairs if i in pivots or j in pivots]
    first = ([{i:1} for i in range(m)] + [{i:1,j:1} for i,j in pairs]
             + [{i:1,j:0} for i,j in stars])
    expected = len(first)
    answers = [exact(r) for r in query_batch(first)]
    if len(answers) != expected:
        raise ValueError("incomplete first batch")
    a = tuple(answers[:m])
    residue = {(i,j): a[i]+a[j]-r for (i,j),r in zip(pairs, answers[m:])}
    loss = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    prev, nxt = [0]*m, [0]*m

    def record(edge, observation):
        i,j = edge
        r = residue[edge]
        diff = a[i]-observation
        if diff not in (0,r):
            raise ArithmeticError("inconsistent double response")
        if not r:
            return
        if not diff:
            i,j = j,i
        if not a[j]:
            raise ArithmeticError("loss into an inactive field")
        loss[i][j] = r
        prev[j] |= 1 << i
        nxt[i] |= 1 << j

    for edge, r in zip(stars, answers[m+len(pairs):]):
        record(edge, r)
    unasked = []
    for (i,j), r in residue.items():
        if not r or i in pivots or j in pivots:
            continue
        if not a[i] and not a[j]:
            raise ArithmeticError("loss into two inactive fields")
        if not a[i] or (nxt[i] & prev[j]):
            loss[i][j] = r
        elif not a[j] or (nxt[j] & prev[i]):
            loss[j][i] = r
        else:
            unasked.append((i,j))
    if unasked:
        second = [{i:1,j:0} for i,j in unasked]
        replies = [exact(r) for r in query_batch(second)]
        if len(replies) != len(unasked):
            raise ValueError("incomplete second batch")
        for edge,r in zip(unasked, replies):
            record(edge, r)
    return Model(a, tuple(tuple(row) for row in loss), m, len(pairs), len(stars)+len(unasked))
