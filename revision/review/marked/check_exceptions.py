"""Test the exceptional-predecessor reduction against raw equation truth tables.

All configurations, budgets and private deletion sets of each tested system
are checked. Segment lengths are found by enumerating role sequences. There
is no min-cut solver and no dependency on the main implementation.
"""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
from random import Random
import argparse
import json

if __package__:
    from .check_confirm import run, term_sum, whole_family, require
else:
    from check_confirm import run, term_sum, whole_family, require


def sample(rng, mode, number):
    n = 3 + number%4
    target = n-1 if number%7 else rng.randrange(n)
    def row(j):
        return (rng.choice([0,0,0,-1,1]),[(i,rng.choice([-1,0,0,1])) for i in range(j)])
    zero = (0,[])
    rules = [row(j) if number%3 else zero for j in range(n)]
    b = run(rules,{})
    private = [[] for _ in range(n)]
    public = [[] for _ in range(n)]
    for j in range(n):
        if rng.random() < 0.7 or j==0:
            private[j] = [row(j) for _ in range(1+int(rng.random()<.24))]
        if mode=="activated-private":
            if private[j]:
                public[j].append((b[j]+1,[]))
                if rng.random()<.3:
                    public[j].append(row(j))
            else:
                # Purely shared site whose action has residual exactly zero.
                c,w = row(j)
                public[j] = [(b[j]-sum(b[i]*a for i,a in w),w)]
        else:
            public[j] = [row(j) for _ in range(rng.choice([0,0,1,1,2]))]
    return rules, private, public, target


def verify(rules,p,u,t,stats):
    n = len(p)
    all_p = sum(1<<j for j in range(n) if p[j])
    fields = [j for j in range(n) if p[j]]
    b = run(rules,{})
    witnesses = [None]*(1<<n)
    # Raw responses, without using reachability or product formulas.
    options = [[(0,None)]+[(1,e) for e in p[j]]+[(2,e) for e in u[j]] for j in range(n)]
    for sel in product(*options):
        private = sum(1<<j for j,(kind,e) in enumerate(sel) if kind==1)
        common = {j:e for j,(kind,e) in enumerate(sel) if kind==2}
        complete = {j:e for j,(kind,e) in enumerate(sel) if kind}
        if run(rules,common)[t]!=run(rules,complete)[t]:
            q = len(common)
            witnesses[private] = q if witnesses[private] is None else min(q,witnesses[private])
        stats["configurations"] += 1
    # Derive incidence by evaluating local rules at a perturbed nominal point.
    shift = [run(rules,{i:(b[i]+1,[])}) for i in range(n)]
    ok = {}
    for i in range(-1,n):
        for j in range(i+1,n):
            for role,menu in [(1,p[j]),(2,u[j])]:
                if i<0:
                    ok[i,j,role] = any(term_sum(b,e)!=b[j] for e in menu)
                else:
                    ok[i,j,role] = any(term_sum(shift[i],e)-term_sum(b,e)
                                       != shift[i][j]-b[j] for e in menu)

    # For each pair of endpoints record all costs by intervening private support.
    segments = {}
    for i in [-1]+fields:
        for j in fields+[n]:
            if i>=j:
                continue
            possible = {}
            for word in product((0,1,2),repeat=j-i-1):
                a, mask, count = i,0,0
                for v,role in enumerate(word,i+1):
                    if not role:
                        continue
                    if not ok[a,v,role]:
                        break
                    if role==1:
                        mask |= 1<<v
                    else:
                        count += 1
                    a = v
                else:
                    if j==n:
                        acceptable = a!=-1 and shift[a][t]!=b[t]
                    else:
                        acceptable = ok[a,j,1]
                    if acceptable:
                        possible[mask] = min(possible.get(mask,n+1),count)
            segments[i,j] = possible
    inf = 10*n+10
    def cost(i,j,allowed=0):
        return min((x for m,x in segments[i,j].items() if (m&allowed)==m),default=inf)
    s = {j:cost(-1,j) for j in fields}
    d = {i:cost(i,n) for i in fields}
    L = {(i,j):cost(i,j) for i,j in combinations(fields,2)}
    exceptional = {i for (i,j),w in L.items() if w<inf and s[j]>1+w}
    inactive = {i for i in fields if not ok[-1,i,2]}
    require(exceptional <= inactive)
    stats["systems"] += 1
    stats["h_"+str(len(exceptional))] += 1
    stats["inactive_but_unexceptional"] += int(bool(inactive-exceptional))
    stats["has_nonactivating_shared_only_sites"] += int(any(
        not p[i] and u[i] and not ok[-1,i,2] for i in range(n)))
    for budget in range(n+1):
        expected = whole_family(witnesses,n,budget)
        singleton_forced = {j for j in fields if s[j]+d[j]<=budget}
        observed_forced = {j for j in fields if all(m>>j&1 for m in expected)}
        require(singleton_forced==observed_forced,s,d,expected)
        free = set(fields)-singleton_forced
        free_mask = sum(1<<i for i in free)
        delta = {j:cost(j,n,free_mask) for j in free}
        xi = {i:cost(-1,i,free_mask) for i in free}
        local_bad = {i for (i,j),w in L.items() if i in free and j in free and
                     w+delta[j]<budget and s[j]>1+w}
        short_bad = {i for (i,j),w in L.items() if i in free and j in free and
                     xi[i]+w+delta[j]<budget and s[j]>1+xi[i]+w}
        require(short_bad <= local_bad)
        stats["xi_smaller_budgets"] += int(len(short_bad)<len(local_bad))
        require(local_bad <= exceptional)
        stats["delta_smaller_budgets"] += int(len(local_bad)<len(exceptional & free))
        stats["delta_required_budgets"] += int(any(
            i in local_bad and j in free and w+delta[j]<budget<=w+d[j]
            and s[j]>1+w for (i,j),w in L.items()))
        for deleted in range(1<<n):
            if deleted & ~all_p:
                continue
            remaining = {j for j in fields if not deleted>>j&1}
            B = exceptional & remaining
            Bmask = sum(1<<j for j in B)
            mu = {j:cost(-1,j,Bmask) for j in remaining}
            low = {(i,j):cost(i,j,Bmask) for i,j in L if i in remaining-exceptional and j in remaining}
            require(all(mu[j]<=1+w for (i,j),w in low.items()))
            forced = {j for j in remaining if mu[j]+d[j]<=budget}
            unsafe = bool(forced)
            if not unsafe:
                seen = {i for i in remaining if s[i]==0}
                for i in sorted(remaining):
                    if i not in seen:
                        continue
                    if d[i]<=budget:
                        unsafe = True
                        break
                    for j in remaining:
                        if j<=i:
                            continue
                        if L[i,j]==0:
                            seen.add(j)
                        if (i,j) in low and low[i,j]+d[j]==budget:
                            seen.add(j)
                            stats["positive_terminal_trials"] += int(low[i,j]>0)
                            stats["terminal_through_bad_trials"] += int(low[i,j]<L[i,j])
            require(unsafe==(deleted not in expected),rules,p,u,t,s,d,L,exceptional,deleted,budget)
            stats["budget_deletion_pairs"] += 1
            # Stronger version with delta, grouping the retained exceptional
            # vertices into source, terminal AND intermediate segments.
            bad = remaining & local_bad
            retained = sum(1<<j for j in bad)
            good = free - local_bad
            blocked = bool(singleton_forced & remaining)
            if not blocked and any(cost(-1,j,retained)+d[j]<=budget for j in bad):
                stats["only_bad_infeasible"] += 1
                blocked = True
            if not blocked:
                new_start = {j:cost(-1,j,retained) for j in good}
                new_tail = {j:cost(j,n,retained) for j in good}
                link = {(i,j):cost(i,j,retained) for i,j in L if i in good and j in good}
                require(all(new_start[j] <= 1+w or w+new_tail[j]>=budget
                            for (i,j),w in link.items()),budget,delta,new_tail,new_start,link)
                kept = good & remaining
                blocked = any(new_start[j]+new_tail[j]<=budget for j in kept)
                if blocked:
                    stats["extra_forced_infeasible"] += 1
                if not blocked:
                    seen = {j for j in kept if new_start[j]==0}
                    for i in sorted(kept):
                        if i not in seen:
                            continue
                        if new_tail[i]<=budget:
                            blocked = True
                            break
                        for j in kept:
                            if j>i and (link[i,j]==0 or link[i,j]+new_tail[j]==budget):
                                seen.add(j)
                                stats["delta_positive_terminal_trials"] += int(link[i,j]>0)
            require(blocked==(deleted not in expected),rules,p,u,t,s,d,L,local_bad,deleted,budget)
            stats["delta_checks"] += 1
            # Tighter exception test; use the shortest-path subgraph, not the
            # zero-prefix simplification. Distances include all legal intermediates.
            bad = remaining & short_bad
            retained = sum(1<<j for j in bad)
            good = free - short_bad
            fail = bool(singleton_forced & remaining)
            if not fail and any(cost(-1,j,retained)+d[j]<=budget for j in bad):
                fail = True
            if not fail:
                start = {j:cost(-1,j,retained) for j in good}
                tail = {j:cost(j,n,retained) for j in good}
                extra = {j for j in good if start[j]+tail[j]<=budget}
                fail = bool(extra & remaining)
                if not fail:
                    usable = good - extra
                    intermediates = sum(1<<i for i in usable|bad)
                    pre = {i:cost(-1,i,intermediates) for i in usable}
                    post = {i:cost(i,n,intermediates) for i in usable}
                    require(all(pre[i]+post[i]>=budget for i in usable))
                    kept = usable & remaining
                    reached = {i for i in kept if start[i]+post[i]==budget}
                    for i in sorted(kept):
                        if i not in reached:
                            continue
                        if pre[i]+tail[i]==budget:
                            fail = True
                            break
                        for j in kept:
                            if j>i and pre[i]+cost(i,j,retained)+post[j]==budget:
                                reached.add(j)
                                stats["xi_positive_prefix_trials"] += int(pre[i]>0)
            require(fail==(deleted not in expected),rules,p,u,t,s,d,L,short_bad,deleted,budget)
            stats["xi_checks"] += 1


def special_cases(stats):
    zero = (0,[])
    one = (1,[])
    copy = lambda i:(0,[(i,1)])
    # P0 is publicly activatable. U1 relays without its own source. P2 and
    # P3 provide a final private segment through a retained exceptional vertex.
    # P2 has no direct activation. For k=1 the source P0 and internal P2
    # are both required to reach P3 within budget.
    verify([zero]*4,[[one],[],[copy(1)],[copy(2)]],
           [[one],[copy(0)],[],[one]],3,stats)
    # An activated private site can use a strictly positive shared segment
    # before entering a terminal private site, without a marked intermediate.
    verify([zero]*3,[[one],[],[copy(1)]],[[one],[copy(0)],[one]],2,stats)
    # Minimal failing example for the shortcut that uses d rather than delta.
    verify([zero]*4,[[],[copy(0)],[copy(1)],[copy(2)]],
           [[one],[],[],[]],3,stats)
    # Both A and B are exceptional. Retaining them permits a purely
    # exceptional chain A,B, even if C is confirmed.
    verify([zero,zero,zero,(0,[(1,1),(2,1)])],
           [[one],[copy(0)],[copy(1)],[]],[[],[],[],[zero]],3,stats)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    args = parser.parse_args()
    rng = Random(20261216)
    report = {}
    for mode in ("activated-private","arbitrary","special"):
        stats = Counter()
        if mode=="special":
            special_cases(stats)
        else:
            for i in range(360):
                verify(*sample(rng,mode,i),stats)
        report[mode] = dict(stats)
    require(report["activated-private"]["h_0"]==360)
    require(report["special"]["terminal_through_bad_trials"]>0)
    require(report["special"]["delta_required_budgets"]>0)
    require(report["special"]["only_bad_infeasible"]>0)
    text = json.dumps(report,indent=2)+"\n"
    print(text)
    if args.out:
        args.out.write_text(text,encoding="utf-8")
