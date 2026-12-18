"""Prefix-only live captions. All times are integer microseconds.

Online calls never accept future observations. The optional offline plan
is deliberately separate. See README.md for the assumptions and proof.
"""
from collections import defaultdict, deque
from dataclasses import dataclass

FAST, SLOW = 200_000, 600_000
ONLINE = ("immediate", "uniform_fast", "uniform_slow", "agreement2_cap",
          "guard", "deadline", "matching")


@dataclass(frozen=True)
class Word:
    uid: int               # unique to this continuous prefix episode
    text: str
    birth: int
    changed: bool          # first divergent token of a replacement


@dataclass(frozen=True)
class Frame:
    t: int
    live: tuple[Word, ...]
    shown: int
    final: bool


class Display:
    """Call step at a raw event or next_timer(), processing input first on ties."""
    def __init__(self, policy, fast=FAST, slow=SLOW, *, offline_misses=None):
        if not 0 <= fast < slow:
            raise ValueError("need 0 <= fast < slow")
        if policy == "offline":
            if offline_misses is None:
                raise ValueError("requires a future-dependent plan")
        elif policy not in ONLINE or offline_misses is not None:
            raise ValueError("invalid online policy or future information supplied")
        self.policy, self.fast, self.slow = policy, fast, slow
        self.misses = offline_misses
        self.live, self.shown, self.serial = (), 0, 0
        self.now, self.done = -1, False
        self.matched = set()
        self.matching = []

    def next_timer(self):
        if self.done:
            return None
        return min((word.birth + delay for word in self.live
                    for delay in (self.fast, self.slow)
                    if word.birth + delay > self.now), default=None)

    def step(self, t, words=None, *, final=False):
        due = self.next_timer()
        if self.done or t <= self.now or (due is not None and t > due):
            raise ValueError("out of order, skipped timer or already final")
        if words is None and (t != due or final):
            raise ValueError("timer must be due; final requires raw text")
        self.now = t
        keep = len(self.live)
        if words is not None:
            keep = 0
            for old, new in zip(self.live, words):
                if old.text != new:
                    break
                keep += 1
            replaced = keep < len(self.live)
            suffix = tuple(Word(self.serial + j, token, t, replaced and j == 0)
                           for j, token in enumerate(words[keep:]))
            self.serial += len(suffix)
            self.live = self.live[:keep] + suffix
            self.shown = min(self.shown, keep)
            self.matched.intersection_update(w.uid for w in self.live)

        if final or self.policy == "immediate":
            self.shown = len(self.live)
        else:
            if self.policy == "agreement2_cap" and words is not None:
                self.shown = max(self.shown, keep)
            self._publish(t)
        self.done = final
        return Frame(t, self.live, self.shown, final)

    def _publish(self, t):
        # All policies have a common hard upper bound. By birth order
        # the slow timer for a later word cannot precede an ancestor's.
        for i, word in enumerate(self.live):
            age = t - word.birth
            if age >= self.slow or self.policy == "uniform_fast" and age >= self.fast:
                self.shown = max(self.shown, i + 1)
            if i < self.shown or word.changed or age != self.fast:
                continue
            if self.policy in ("deadline", "agreement2_cap"):
                self.shown = i + 1
            if self.policy == "offline" and word.uid not in self.misses:
                self.shown = i + 1
            if self.policy == "matching":
                blocker = next((w for w in self.live[:i] if w.changed
                                and t < w.birth + self.slow
                                and w.uid not in self.matched), None)
                if blocker is None:
                    self.shown = i + 1
                else:
                    self.matched.add(blocker.uid)
                    self.matching.append((blocker.uid, word.uid))
        # Independent timers with holes forbidden. A blocked word is
        # released on natural maturation, unless forced through earlier.
        if self.policy in ("guard", "matching"):
            while self.shown < len(self.live):
                word = self.live[self.shown]
                wait = self.slow if word.changed else self.fast
                if t < word.birth + wait:
                    break
                self.shown += 1


def replay(trace, controller):
    """The final observation is the only one with final=True."""
    frames = []
    for t, words, final in trace:
        while (wake := controller.next_timer()) is not None and wake < t:
            frames.append(controller.step(wake))
        frames.append(controller.step(t, words, final=final))
    if not controller.done:
        raise ValueError("missing final observation")
    return frames


def audit(frames, fast=FAST, slow=SLOW):
    """One charge per continuous prefix, plus actual erasures and delay."""
    early, late, hard, ordinary_due = set(), set(), set(), set()
    first, old, erased, rewritten, at_final = {}, set(), [], 0, 0
    for f in frames:
        visible = {w.uid for w in f.live[:f.shown]}
        removed = old - visible
        rewritten += bool(removed)
        erased.extend(f.t - first[k] for k in removed)
        for k in visible:
            first.setdefault(k, f.t)
        old = visible
        if f.final:
            at_final = len(removed)
            continue  # a final flush does not count as premature publication
        for w in f.live:
            age = f.t - w.birth
            if w.changed and age < slow and w.uid in visible:
                early.add(w.uid)
            if not w.changed and age == fast:
                ordinary_due.add(w.uid)
                if w.uid not in visible:
                    late.add(w.uid)
            if age >= slow and w.uid not in visible:
                hard.add(w.uid)
    delays = [first[w.uid] - w.birth for w in frames[-1].live]
    return dict(early=len(early), late=len(late), violations=len(early) + len(late),
                hard=len(hard), ordinary_due=len(ordinary_due), erasures=len(erased),
                final_erasures=at_final, rewrite_events=rewritten,
                erased_us=sum(erased), delays=delays)


@dataclass(frozen=True)
class Graph:
    # An edge ((charge kind, episode), deadline episode)
    edges: frozenset
    forced_erasures: int
    revoked: int


def conflicts(frames, fast=FAST, slow=SLOW):
    """Offline only. The graph is determined by the raw observations and clocks."""
    seen = {w.uid for f in frames if not f.final for w in f.live}
    revoked = seen.difference(w.uid for w in frames[-1].live)
    forced = {w.uid for f in frames if not f.final for w in f.live
              if f.t - w.birth == slow} & revoked
    edges = set()
    for f in frames:
        if f.final:
            continue
        for i, later in enumerate(f.live):
            if later.changed or f.t != later.birth + fast:
                continue
            for prior in f.live[:i + 1]:
                if prior.changed and f.t < prior.birth + slow:
                    edges.add((("early", prior.uid), later.uid))
                if prior.uid in revoked and prior.uid not in forced:
                    edges.add((("erase", prior.uid), later.uid))
    return Graph(frozenset(edges), len(forced), len(revoked))


def minimum_cover(graph, early_weight=1, late_weight=1, erase_weight=None):
    """Return missed deadline IDs and exact objective using an s-t minimum cut.

    None for erase_weight means lexicographic minimization: first weighted
    violations, then erased words. Explicit nonnegative integers give a sum.
    """
    scale = graph.revoked + 1 if erase_weight is None else 1
    costs = {"early": early_weight * scale, "late": late_weight * scale,
             "erase": 1 if erase_weight is None else erase_weight}
    if any(type(c) is not int or c < 0 for c in costs.values()):
        raise ValueError("weights must be nonnegative integers")
    src, sink = ("s",), ("t",)
    left = {a for a, _ in graph.edges}
    right = {("late", b) for _, b in graph.edges}
    inf = 1 + sum(costs[v[0]] for v in left | right)
    residual = defaultdict(dict)

    def arc(a, b, cap):
        residual[a][b] = cap
        residual[b][a] = 0

    for v in sorted(left):
        arc(src, v, costs[v[0]])
    for v in sorted(right):
        arc(v, sink, costs[v[0]])
    for a, b in sorted(graph.edges):
        arc(a, ("late", b), inf)

    # Edmonds-Karp; utterance graphs are small.
    flow = 0
    while True:
        prev, q = {src: None}, deque([src])
        while q and sink not in prev:
            v = q.popleft()
            for w, cap in residual[v].items():
                if cap and w not in prev:
                    prev[w] = v
                    q.append(w)
        if sink not in prev:
            break
        v, amount = sink, inf
        while v != src:
            u = prev[v]
            amount, v = min(amount, residual[u][v]), u
        v = sink
        while v != src:
            u = prev[v]
            residual[u][v] -= amount
            residual[v][u] += amount
            v = u
        flow += amount
    cover = (left - prev.keys()) | (right & prev.keys())
    assert all(a in cover or ("late", b) in cover for a, b in graph.edges)
    assert sum(costs[v[0]] for v in cover) == flow
    misses = frozenset(v[1] for v in cover if v[0] == "late")
    return misses, flow + graph.forced_erasures * costs["erase"]
