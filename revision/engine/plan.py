"""Canonical state for an observed subset of an additive dependency forest."""

from __future__ import annotations

import json
from bisect import bisect_left
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from itertools import pairwise

Forest = dict[str, str | None]
Signature = tuple[tuple[str, tuple[str, ...]], ...]


def _name(value: object) -> str:
    if type(value) is not str or not value:
        raise ValueError("field names must be nonempty strings")
    return value


def _integer(value: object) -> int:
    if type(value) is not int:  # bool must not silently become 0 or 1
        raise ValueError("values and k must be integers")
    return value


def _trim(forest: Forest, targets: set[str]) -> Forest:
    """Validate even discarded components and keep ancestors of targets."""
    children = dict.fromkeys(forest, 0)
    for parent in forest.values():
        if parent is not None:
            children[parent] += 1
    leaves = [x for x, count in children.items() if not count]
    keep = targets.copy()
    while leaves:
        x = leaves.pop()
        parent = forest[x]
        if parent is not None:
            if x in keep:
                keep.add(parent)
            children[parent] -= 1
            if not children[parent]:
                leaves.append(parent)
    if any(children.values()):
        raise ValueError("cycle in dependency forest")
    return {x: forest[x] for x in keep}


def _canonical_single(forest: Forest, targets: set[str]) -> Forest:
    """Forget exactly those ancestor orders that no single edit can observe.

    A block consists of vertices with the same nonempty set of target
    descendants. A vertex shares its child's block iff it is not a target
    and has just that one child in the trimmed forest. Each block has at
    most one target, which must remain at the bottom. Canonically reorder
    the other vertices, then reconnect the blocks via their new endpoints.
    """
    children = dict.fromkeys(forest, 0)
    for parent in forest.values():
        if parent is not None:
            children[parent] += 1
    ends = {x for x in forest if x in targets or children[x] != 1}
    result: Forest = {}
    incoming: Forest = {}
    new_end: dict[str, str] = {}
    for end in ends:
        block = [end]
        parent = forest[end]
        while parent is not None and parent not in ends:
            block.append(parent)
            parent = forest[parent]
        block.sort(key=lambda x: (x in targets, x))
        incoming[block[0]] = parent
        new_end[end] = block[-1]
        for a, b in pairwise(block):
            result[b] = a
    for start, parent in incoming.items():
        result[start] = None if parent is None else new_end[parent]
    return result


def _unique_keys(pairs: list[tuple[str, object]]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON key")
    return result


@dataclass(frozen=True, slots=True, init=False)
class Plan:
    """Immutable snapshot. Every apply() starts from the same baseline."""

    k: int
    _names: tuple[str, ...]
    _values: tuple[int | None, ...]
    _parents: tuple[int, ...]
    _outputs: tuple[int, ...]

    def __init__(
        self,
        values: Mapping[str, int],
        parents: Mapping[str, str | None],
        targets: Iterable[str],
        k: int,
    ) -> None:
        if _integer(k) < 1:
            raise ValueError("k must be positive")
        if not isinstance(values, Mapping) or not isinstance(parents, Mapping):
            raise ValueError("values and parents must be mappings")
        baseline = {_name(x): _integer(v) for x, v in values.items()}
        forest: Forest = dict.fromkeys(baseline)
        for x, parent in parents.items():
            if _name(x) not in forest or (parent is not None and _name(parent) not in forest):
                raise ValueError("unknown field in parents")
            forest[x] = parent
        if isinstance(targets, (str, bytes)) or not isinstance(targets, Iterable):
            raise ValueError("targets must be a collection of field names")
        observed: set[str] = set()
        for x in targets:
            if _name(x) not in forest or x in observed:
                raise ValueError(f"unknown or duplicate target: {x!r}")
            observed.add(x)
        forest = _trim(forest, observed)
        if k == 1:
            forest = _canonical_single(forest, observed)
        names = tuple(sorted(baseline))
        index = {x: i for i, x in enumerate(names)}
        object.__setattr__(self, "k", k)
        object.__setattr__(self, "_names", names)
        object.__setattr__(self, "_values", tuple(baseline[x] if x in forest else None for x in names))
        object.__setattr__(self, "_parents", tuple(index.get(forest.get(x), -1) for x in names))
        object.__setattr__(self, "_outputs", tuple(index[x] for x in sorted(observed)))

    @property
    def targets(self) -> tuple[str, ...]:
        return tuple(self._names[i] for i in self._outputs)

    def apply(self, updates: Mapping[str, int]) -> dict[str, int]:
        """Apply at most k simultaneous absolute assignments, returning targets."""
        if not isinstance(updates, Mapping) or len(updates) > self.k:
            raise ValueError(f"updates must be a mapping of at most {self.k} fields")
        # -1 represents the absence of an updated ancestor. A specified
        # zero delta is still binding and shields descendants from upstream.
        delta = {-1: 0}
        for x, value in updates.items():
            i = bisect_left(self._names, _name(x))
            if i == len(self._names) or self._names[i] != x:
                raise ValueError(f"unknown field: {x!r}")
            _integer(value)
            base = self._values[i]
            if base is not None:
                delta[i] = value - base
        result = {}
        for i in self._outputs:
            path = []
            j = i
            while j not in delta:
                path.append(j)
                j = self._parents[j]
            for node in path:
                delta[node] = delta[j]
            base = self._values[i]
            assert base is not None
            result[self._names[i]] = base + delta[i]
        return result

    def signature(self) -> Signature:
        """Expand for auditing. Single-edit order is deliberately unobservable."""
        rows = []
        for i in self._outputs:
            chain = []
            j = i
            while j != -1:
                chain.append(self._names[j])
                j = self._parents[j]
            if self.k == 1:
                chain.sort()
            rows.append((self._names[i], tuple(chain)))
        return tuple(rows)

    def _record(self) -> dict:
        return {
            "version": 1,
            "k": self.k,
            "values": dict(zip(self._names, self._values)),
            "parents": {self._names[i]: self._names[p]
                        for i, p in enumerate(self._parents) if p != -1},
            "targets": list(self.targets),
        }

    def to_json(self) -> str:
        """Stable JSON. A null baseline marks a known but irrelevant field."""
        return json.dumps(self._record(), ensure_ascii=False, separators=(",", ":"))

    @classmethod
    def from_json(cls, text: str) -> Plan:
        """Accept only a valid canonical plan, never a partial state."""
        if not isinstance(text, str):
            raise ValueError("expected JSON text")
        record = json.loads(text, object_pairs_hook=_unique_keys)
        if (not isinstance(record, dict)
                or set(record) != {"version", "k", "values", "parents", "targets"}
                or _integer(record["version"]) != 1
                or not isinstance(record["values"], dict)
                or not isinstance(record["targets"], list)):
            raise ValueError("invalid plan schema or version")
        values = {x: (0 if v is None else v) for x, v in record["values"].items()}
        plan = cls(values, record["parents"], record["targets"], record["k"])
        if plan._record() != record:
            raise ValueError("inconsistent or noncanonical plan")
        return plan


def compile_plan(
    values: Mapping[str, int],
    parents: Mapping[str, str | None],
    targets: Iterable[str],
    k: int,
) -> Plan:
    """Compile a forest. Omitted or explicitly null parents designate roots."""
    return Plan(values, parents, targets, k)
