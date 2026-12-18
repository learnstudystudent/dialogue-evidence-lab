"""Standalone audit, using only the library under test and the standard library."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt
import json
from pathlib import Path
from random import Random
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "additive")]
import local
from local import dot, require
import scheme


def geometry(data):
    n = len(data["costs"])
    breaks = set(data.get("break_after", []))
    return tuple((l, r) for r in range(n) for l in reversed(range(r+1))
                 if r-l < data["width"] and not breaks.intersection(range(l+1, r+1)))


def all_masks(data, cells):
    cost = data["costs"]
    for mask in range(2**len(cost)):
        take = {j for j in range(len(cost)) if mask >> j & 1}
        if (len(take) <= data["max_items"] and
                sum(cost[j] for j in take) <= data.get("max_cost", sum(cost))):
            yield mask, tuple(int(set(range(l,r+1)) <= take) for l,r in cells)


def multiset_tables(n, cells, M):
    """All integer tables of mass M, with no fixed margins or balance DP."""
    for indices in combinations_with_replacement(range(len(cells)), M):
        a,b,v = [0]*n,[0]*n,[0]*len(cells)
        for i in indices:
            l,r = cells[i]
            a[l] += 1
            b[r] += 1
            v[i] += 1
        yield a+b,tuple(v)


def mask(items):
    return sum(1 << (j-1) for j in items)


def flatten(matrix):
    return tuple(v for row in matrix for v in row)


class Trace:
    def __init__(self, game):
        self.game, self.calls = game, []

    def __getattr__(self, name):
        return getattr(self.game, name)

    def response(self, weights, scale=0):
        result = self.game.response(weights, scale)
        self.calls.append((flatten(weights), scale, result))
        return result


def audit_game(data, M, L, G, stats):
    report = scheme.solve(data, M, L, G)
    require(scheme.check(report) == report["bounds"], "certificate check")
    cells = geometry(data)
    n = len(data["costs"])
    h = min(n,data["width"])
    q = isqrt(h-1) + 1
    players = dict(all_masks(data,cells))
    N = L*L
    # Reconstruct the chosen projection and minimise D over the entire grid.
    p = report["projection"]
    a,b = [0]*n,[0]*n
    for l,r,m in p["rounded_witness"]:
        require((l-1,r-1) in cells and m > 0, "illegal projection")
        a[l-1] += m
        b[r-1] += m
    orig = data["start_mass"] + data["end_mass"]
    T = sum(data["start_mass"])
    minimum = None
    tables = []
    for endpoints,table in multiset_tables(n,cells,M):
        stats["projection_candidates"] += 1
        distance = sum(abs(x*T-y*M) for x,y in zip(endpoints,orig))
        if minimum is None or distance < minimum:
            minimum = distance
        if endpoints == a+b:
            tables.append(table)
    D = F(minimum,M*T)
    require(tables and D == F(p["l1_mass_error"]) and D <= F(n,M), data, p)
    k = min(n,data["max_items"])
    c = 0 if not k else 1 if h == 1 else k + int(h>=3)
    eta = min(F(1), c*D/2)
    require(eta == F(p["loss_error_bound"]), data, p)
    if len(tables) > 1:
        stats["multiple_tables"] += 1
    # All pure defenders and all attacks on the selected pair of margins.
    attacks = {(v,y):dot(v,flags) for v in tables for y,flags in players.items()}
    if n == M == 6 and h == 5:
        # Match an upper and a lower bound independently of the reported mixture.
        payoff = {v: max(attacks[v,y] for y in players) for v in tables}
        trial = [players[mask(ids)] for ids in ([1,2,4],[1,2,5],[2,5,6])]
        upper = max(sum(payoff[v]-dot(v,x) for x in trial) for v in tables)
        lower = max(min(sum(payoff[v]-dot(v,x) for v in triplet) for x in players.values())
                    for triplet in combinations_with_replacement(tables,3))
        require(upper == lower == 2 and D == 0, lower, upper)
        stats["exact_width_five_value"] = str(F(lower,3*M))
    stats["pure_defenses"] += len(players)
    stats["pure_attacks"] += len(attacks)
    rounded = dict(data,start_mass=a,end_mass=b)
    game = Trace(scheme.Game(rounded))
    scheme.train(game,L,G)
    require(len(game.calls) == 2*N, "incorrect number of calls")
    gz = [F(0)]*len(cells)
    gs = gz.copy()
    choices, scenarios = Counter(), Counter()
    for step in range(N):
        z,s = [],[]
        for r,B in enumerate(b):
            idx = [i for i,(_,j) in enumerate(cells) if j == r]
            if B:
                u,v = local.update(tuple(gz[i] for i in idx),tuple(gs[i] for i in idx),q,L,G)
                z.extend(G*x for x in u)
                s.extend(G*x for x in v)
            else:
                z.extend([0]*len(idx))
                s.extend([0]*len(idx))
        weights = tuple(int(m*b[r]) for m,(_,r) in zip(s,cells))
        z = tuple(map(int,z))
        w1, scale, (v1,y,table) = game.calls[2*step]
        w2, scale2, (v2,x) = game.calls[2*step+1]
        require(w1==z and w2==weights and scale==G and not scale2, "strategy update",step)
        t = flatten(table)
        best = max(G*gain - dot(m,z) for (m,_),gain in attacks.items())
        require((t,y) in attacks and v1==G*attacks[t,y]-dot(t,z)==best, "attack",step)
        require(x in players and v2==dot(weights,players[x])==max(dot(weights,v)
                for v in players.values()), "defense",step)
        choices[x] += 1
        scenarios[t,y] += 1
        for i,(_,r) in enumerate(cells):
            if b[r]:
                gz[i] += F(t[i],b[r]) - F(s[i],G)
                gs[i] += F(z[i],G) - players[x][i]
        stats["checked_rounds"] += 1

    # Read the delivered witness independently, not via the producer's parsers.
    rec_choices, rec_scenarios = Counter(), Counter()
    for row in report["witness"]["choices"]:
        rec_choices[mask(row["selected"])] += row["count"]
    for row in report["witness"]["scenarios"]:
        vector = [0]*len(cells)
        for l,r,m in row["table"]:
            vector[cells.index((l-1,r-1))] += m
        rec_scenarios[tuple(vector),mask(row["rival"])] += row["count"]
    require(choices == rec_choices and scenarios == rec_scenarios, "witness mismatch")
    def difference(t,y,x):
        return attacks[t,y]-dot(t,players[x])
    hi = F(max(sum(w*difference(t,y,x) for x,w in choices.items())
               for t,y in attacks),M*N)
    lo = F(min(sum(w*difference(t,y,x) for (t,y),w in scenarios.items())
               for x in players),M*N)
    theory = F(7*q,4*L)+F(2,G)
    bounds = report["bounds"]
    expect = max(F(0), lo-eta), min(F(1), hi+eta)
    require((lo,hi) == (F(bounds["projected_lower_raw"]),F(bounds["projected_loss"])),
            "wrong endpoints")
    require(tuple(map(F,bounds["original_value_bounds"]))==expect, "original interval")
    require(F(bounds["additive_error_at_most"])==expect[1]-expect[0]
            and F(bounds["a_priori_error_at_most"])==min(F(1),theory+2*eta)
            and hi-lo <= theory, "gap error")
    for target in ("1", "1/5", "1/100"):
        plan = scheme.plan(data,target)
        zeta = F(c*n,plan["M"]) if plan["M"] != T else F(0)
        gamma = F(7*q,4*plan["L"]) + F(2,plan["grid"])
        require(gamma + zeta == F(plan["error_bound"]) <= F(target), plan)
        stats["parameter_plans"] += 1
    stats["games"] += 1
    stats["mixed_defenders"] += len(choices)>1
    stats["positive_gaps"] += hi>lo
    stats["nontrivial_projection"] += D>0
    stats["large_integer_inputs"] += max(*orig,*data["costs"]) > 2**64
    return report


def audit():
    rng = Random(90143)
    stats = Counter()
    # Ambiguous tables including a nontrivial overlap on two consecutive columns.
    for L,G in ((1,1), (3,5), (5,10), (7,3), (10,20)):
        data = dict(start_mass=[1,2,1,0],end_mass=[0,1,2,1],max_items=2,width=4,
                    costs=[1,1,1,1],max_cost=2)
        audit_game(data,4,L,G,stats)
    # Six-position instance from wide/solve.py, known exact value 1/9.
    data = dict(start_mass=[1,2,1,1,1,0],end_mass=[0,2,0,1,1,2],
                width=5,max_items=3,costs=[1]*6,max_cost=3)
    report = audit_game(data,6,9,18,stats)
    lo,hi = map(F,report["bounds"]["original_value_bounds"])
    require(lo <= F(1,9) <= hi, lo, hi)
    stats["width_five_interval"] = [str(lo), str(hi)]
    for i in range(75):
        n = rng.randrange(1,7)
        h = rng.randrange(1,n+3)
        unit = 2**113 + 13 if i%4 == 0 else 1
        data = dict(width=h, max_items=rng.randrange(n+2),
                    costs=[rng.randrange(5)*unit + rng.randrange(3) for _ in range(n)],
                    break_after=[j for j in range(1,n) if rng.random()<.18])
        if i%3:
            data["max_cost"] = rng.randrange(sum(data["costs"])+1)
        cells = geometry(data)
        a,b = [0]*n,[0]*n
        for _ in range(rng.randrange(1,8)):
            l,r = rng.choice(cells)
            m = rng.randrange(1, 4*unit+1)
            a[l] += m
            b[r] += m
        data.update(start_mass=a, end_mass=b)
        audit_game(data, rng.randrange(1,5), rng.randrange(1,5), rng.randrange(1,8), stats)
    for section, key, replacement in (
        ("bounds","projected_loss","-9"),
        ("witness","choices",[]),
        ("witness","scenarios",[]),
        ("projection","l1_mass_error","-1"),
    ):
        copy = deepcopy(report)
        copy[section][key] = replacement
        try:
            scheme.check(copy)
        except ValueError:
            stats["detected_tampering"] += 1
        else:
            raise AssertionError(key)
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(dict(game=audit(),local=local.audit()),indent=2))
