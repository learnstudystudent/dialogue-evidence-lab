"""Exact joint outcomes of simultaneous edits given only a single-edit plan."""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Set
from dataclasses import dataclass
from math import prod

from .plan import Plan, _integer, _name


@dataclass(frozen=True, slots=True)
class Question:
    """One choice of a shared shift for a nonempty group of affected targets."""

    _baseline: tuple[tuple[str, int], ...]
    deltas: tuple[int, ...]

    @property
    def targets(self) -> tuple[str, ...]:
        return tuple(x for x, _ in self._baseline)

    @property
    def options(self) -> tuple[dict[str, int], ...]:
        """Absolute values to show the user, in the same order as deltas."""
        return tuple({x: b + d for x, b in self._baseline} for d in self.deltas)

    @property
    def prompt(self) -> str:
        """A simple prompt for raw integers. Clients may format options by unit."""
        choices = ["、".join(f"{x}={v}" for x, v in option.items()) for option in self.options]
        return "这些字段应一起采用哪组结果？\n" + "\n".join(
            f"{i}. {choice}" for i, choice in enumerate(choices, start=1)
        )


@dataclass(frozen=True, slots=True)
class Clarification:
    """A fixed partial assignment times independent groups of joint options."""

    _certain: tuple[tuple[str, int], ...]
    questions: tuple[Question, ...]

    @property
    def certain(self) -> dict[str, int]:
        return dict(self._certain)

    @property
    def count(self) -> int:
        return prod(len(q.deltas) for q in self.questions)

    def resolve(self, deltas: Iterable[int] = ()) -> dict[str, int]:
        """Accept one actual shift per question, not option indices."""
        if not isinstance(deltas, Iterable) or isinstance(deltas, (str, bytes, Set, Mapping)):
            raise ValueError("provide an ordered iterable of selected shifts")
        choices = tuple(deltas)
        if len(choices) != len(self.questions):
            raise ValueError("one shift is required for each question")
        result = self.certain
        for q, d in zip(self.questions, choices):
            if _integer(d) not in q.deltas:
                raise ValueError(f"invalid shift for targets {q.targets!r}")
            result.update((x, b + d) for x, b in q._baseline)
        return dict(sorted(result.items()))


def clarify(plan: Plan, updates: Mapping[str, int]) -> Clarification:
    """Describe all outputs consistent with a k=1 plan, without raising its k.

    A single-edit plan fixes the tree of nonempty target-support blocks but
    forgets the order of the nontarget nodes within each block. All targets
    reached through one edited block see the same closest edited member.
    """
    if not isinstance(plan, Plan) or plan.k != 1:
        raise ValueError("clarify requires a single-edit plan")
    if not isinstance(updates, Mapping):
        raise ValueError("updates must map field names to absolute values")

    index = {x: i for i, x in enumerate(plan._names)}
    shifts: dict[int, int] = {}
    for x, value in updates.items():
        if _name(x) not in index:
            raise ValueError(f"unknown field: {x!r}")
        _integer(value)
        i = index[x]
        base = plan._values[i]
        if base is not None:
            shifts[i] = value - base

    # Recover blocks directly from the canonical forest. A block ends at a
    # target or a fork. Irrelevant fields have no value and no outgoing edges.
    targets = set(plan._outputs)
    children = [0] * len(plan._names)
    for parent in plan._parents:
        if parent != -1:
            children[parent] += 1
    ends = targets | {i for i, n in enumerate(children) if n > 1}
    up: dict[int, int] = {}
    possible: dict[int, set[int]] = {-1: {0}}  # virtual parent of all roots
    for end in ends:
        candidates = set()
        node = end
        while True:
            if node in shifts:
                candidates.add(shifts[node])
            node = plan._parents[node]
            if node == -1 or node in ends:
                break
        up[end] = node
        if end in targets and end in shifts:
            # A target is always last in its own block, including a zero edit.
            possible[end] = {shifts[end]}
        elif candidates:
            possible[end] = candidates

    # Memoize the nearest edited block. Blocks completely hidden by nearer
    # edits never reach a target and cannot give rise to spurious questions.
    source = {b: b for b in possible}
    certain = []
    groups: dict[int, list[tuple[str, int]]] = {}
    for t in plan._outputs:
        block = t
        path = []
        while block not in source:
            path.append(block)
            block = up[block]
        chosen = source[block]
        for b in path:
            source[b] = chosen
        name, initial = plan._names[t], plan._values[t]
        assert initial is not None
        options = possible[chosen]
        if len(options) == 1:
            certain.append((name, initial + next(iter(options))))
        else:
            groups.setdefault(chosen, []).append((name, initial))

    # Target iteration is sorted, so each group and the first target of
    # each group are ordered. Expanding the Cartesian product is unnecessary.
    questions = tuple(Question(tuple(members), tuple(sorted(possible[b])))
                      for b, members in groups.items())
    return Clarification(tuple(certain), questions)
