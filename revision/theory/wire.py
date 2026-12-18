"""Headerless, fixed-width, big-endian structure index for engine.Plan.

Sender and receiver must share field names, baseline values, targets and k.
The payload has no authentication or schema identifier. A different in-range
index or a mismatched external schema can decode to another valid plan.
"""

from collections.abc import Iterable, Mapping
from itertools import pairwise

from engine import Plan, compile_plan
from .codec import _parents, _schema, _skeleton, rank_state, unrank_state
from .counts import min_bits


def _size(n: int, t: int, k: int) -> int:
    return (min_bits(n, t, k) + 7) // 8


def _restore(values, targets, hidden, k, signature):
    parents = {}
    if targets:
        word, slots = _skeleton(targets, hidden, k, signature)
        up = _parents(word)
        # The terminal, if any, is the bottom of its block. Ordered signatures
        # specify the hidden chain; unordered signatures admit any such chain.
        for i, target in enumerate(targets, 1):
            slots[i].insert(0, target)
        for i in range(1, len(slots)):
            parents.update(pairwise(slots[i]))
            if up[i]:
                parents[slots[i][-1]] = slots[up[i]][0]
    return compile_plan(values, parents, targets, k)


def pack(plan: Plan, values: Mapping[str, int]) -> bytes:
    """Pack the structure only, checking names and all baselines retained by Plan."""
    if not isinstance(plan, Plan) or not isinstance(values, Mapping):
        raise ValueError("expected Plan and baseline mapping")
    targets, hidden = _schema(values, plan.targets, plan.k)
    signature = plan.signature()
    index = rank_state(values, targets, plan.k, signature)
    if _restore(values, targets, hidden, plan.k, signature) != plan:
        raise ValueError("shared schema or retained baseline does not match plan")
    return index.to_bytes(_size(len(values), len(targets), plan.k), "big")


def unpack(digest: bytes, values: Mapping[str, int], targets: Iterable[str], k: int) -> Plan:
    """Reject bad length, nonzero high padding bits and any unused class index."""
    if type(digest) is not bytes or not isinstance(values, Mapping):
        raise ValueError("expected bytes and baseline mapping")
    targets, hidden = _schema(values, targets, k)
    if k < 1 or len(digest) != _size(len(values), len(targets), k):
        raise ValueError("invalid budget or payload length")
    signature = unrank_state(values, targets, k, int.from_bytes(digest, "big"))
    return _restore(values, targets, hidden, k, signature)
