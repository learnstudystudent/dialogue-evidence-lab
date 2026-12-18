"""Independent checks for endpoint projection and path-graph semantics."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import accumulate, combinations_with_replacement as cwr, product
from pathlib import Path
from random import Random
import argparse
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "band_lp"))
from scale import project, verify_projection
from domain import Domain, error_bound, error_coefficient, quantize


def cells(n, h, cuts):
    return [(i,j) for i in range(n) for j in range(i,min(n,i+h))
            if all(not i < c <= j for c in cuts)]


def histogram(seq, n):
    return tuple(seq.count(i) for i in range(n))


def ranked(n, total, alphabet):
    # Sorted unit lists can be coupled coordinatewise in a constant-width band.
    v = [(x,histogram(x,n)) for x in cwr(range(n),total)]
    return [(a,b) for l,a in v for r,b in v if all(e in alphabet for e in zip(l,r))]


def common_shift(pair, T, M, t):
    def quant(row):
        x = [0] + [(a*M+t)//T for a in accumulate(row)]
        return tuple(b-a for a,b in zip(x,x[1:]))
    return tuple(map(quant,pair))


def projection_test():
    tally = Counter()
    equality, strict = None, None
    for n in range(1,5):
        for h in range(1,n+1):
            for mask in range(1<<(n-1)):
                cuts = [i+1 for i in range(n-1) if mask>>i&1]
                alphabet = set(cells(n,h,cuts))
                possible = {M:set(ranked(n,M,alphabet)) for M in range(1,5)}
                for T in range(1,5):
                    # Check feasibility and infeasibility of every input margin pair.
                    rows = [histogram(seq,n) for seq in cwr(range(n),T)]
                    for a,b in product(rows,repeat=2):
                        tally['domain_inputs'] += 1
                        data = dict(start_mass=a,end_mass=b,costs=[1]*n,max_items=n,
                                    width=h,break_after=cuts)
                        try:
                            Domain.parse(data)
                            accepted = True
                        except ValueError:
                            accepted = False
                        assert accepted == ((a,b) in possible[T])
                        if not accepted:
                            continue
                        tally['feasible_inputs'] += 1
                        for M in range(1,5):
                            tally['projections'] += 1
                            def err(pair):
                                return sum(abs(x*M-y*T) for x,y in zip(a+b,pair[0]+pair[1]))
                            best = min(map(err,possible[M]))
                            tally['candidate_pairs'] += len(possible[M])
                            rounded,cert = project(data,M)
                            assert verify_projection(data,cert) == rounded
                            chosen = tuple(tuple(rounded[k]) for k in ('start_mass','end_mass'))
                            assert chosen in possible[M] and err(chosen)==best
                            assert F(cert['l1_mass_error']) == F(best,T*M)
                            c = 1 if h==1 else (n if h==2 else n+1)
                            assert F(cert['l1_coefficient'])==F(c,2)
                            assert F(cert['loss_error_bound'])==min(1,F(c*best,2*T*M))
                            assert best <= n*T
                            shift = [common_shift((a,b),T,M,t) for t in range(T)]
                            assert set(shift) <= possible[M]
                            errors = list(map(err,shift))
                            tally['shift_checks'] += T
                            exact = sum(2*r*(T-r) for r in (x*M%T for x in a+b))
                            assert sum(errors) == exact
                            assert min(errors) <= n*T and best <= min(errors)
                            assert F(cert['cumulative_floor_l1'])==F(errors[0],T*M)
                            if best == n*T:
                                tally['n_over_M_equality'] += 1
                                if equality is None:
                                    equality = dict(data=data,M=M,D=str(F(best,T*M)))
                            if best < min(errors):
                                tally['strictly_better_than_every_shift'] += 1
                                if strict is None:
                                    strict = dict(data=data,M=M,D=str(F(best,T*M)),
                                                  shift_D=[str(F(x,T*M)) for x in errors],
                                                  projected=chosen)
    return dict(tally=dict(tally),equality=equality,strict=strict)


def mask(edge):
    i,j=edge
    return ((1<<(j+1))-1) ^ ((1<<i)-1)


def path_test(n=7):
    # Enumerate all simple alternating paths without a forward shortcut,
    # independently of the masses. A single path stays within one segment.
    tally = Counter()
    sharp = []
    for h in range(1,n+1):
        g = defaultdict(list)
        pos = set(cells(n,h,[]))
        for i,j in sorted(pos):
            g[i].append(j+n)
            g[j+n].append(i)
        choices = list(range(1<<n))
        hits = {e:[int(x & mask(e)==mask(e)) for x in choices] for e in pos}
        def visit(path, plus, minus, w):
            if len(path)>1:
                tally['paths'] += 1
                e = int(path[0]>=n) + int(path[-1]<n)
                assert len(minus)==len(plus)+e-1
                lo,hi = 0,0
                by_budget = [[0,0] for k in range(n+1)]
                for x,v in enumerate(w):
                    b = by_budget[x.bit_count()]
                    b[0] = min(b[0],v)
                    b[1] = max(b[1],v)
                if len(plus)>1:
                    inc = plus[1][0]>plus[0][0]
                    assert all((i<u and j<v) if inc else (i>u and j>v)
                               for (i,j),(u,v) in zip(plus,plus[1:]))
                    tally['increasing' if inc else 'decreasing'] += 1
                else:
                    inc = True
                for k,(l,r) in enumerate(by_budget):
                    lo,hi = min(lo,l),max(hi,r)
                    assert lo>=-k and hi<=k
                    assert hi<=1 if inc else lo>=-e
                    assert hi-lo<=min(2*k,k+e)
                    if h==2:
                        assert hi-lo<=k
                    if h==1:
                        assert hi-lo<=1
                    tally['path_budget_checks'] += 1
                    if e==2 and hi-lo==k+2 and k>=2 and not sharp:
                        sharp.append(dict(h=h,k=k,plus=plus,minus=minus,low=lo,high=hi))
            u = path[-1]
            for v in g[u]:
                if v in path:
                    continue
                if u<n:
                    if any(a<n and (a,v-n) in pos for a in path[:-1]):
                        continue
                    edge = (u,v-n)
                    visit(path+[v],plus+[edge],minus,[a+b for a,b in zip(w,hits[edge])])
                else:
                    edge = (v,u-n)
                    visit(path+[v],plus,minus+[edge],[a-b for a,b in zip(w,hits[edge])])
        for u in range(2*n):
            visit([u],[],[],[0]*len(choices))
    return dict(n=n,tally=dict(tally),possible_extra_unit_example_0based=sharp)


def sharp_examples():
    # A symbolic proof is in the README. Check the arithmetic and the scores
    # directly, and enumerate every budget choice on the small examples.
    checked,exhaustive = 0,0
    samples = []
    for h in [1,2,3]:
        for k in range(1,13):
            for B in [1,1000]:
                n = 2*k if h==1 else 3*k
                X = set(range(1,2*k,2))
                if h==1:
                    Y = set(range(2,2*k+1,2))
                elif h==2:
                    Y = set(range(2*k+1,n+1))
                else:
                    Y = {2*k} | set(range(2*k+2,n+1))
                common = {(i,i):B for i in sorted(Y)}
                if B>1:
                    common.update({(i,i):B-1 for i in sorted(X)})
                p,q = Counter(common),Counter(common)
                if h==1:
                    p.update((i,i) for i in sorted(Y))
                    q.update((i,i) for i in sorted(X))
                elif h==2:
                    p.update((i,i+1) for i in range(1,2*k))
                    q.update((i,i) for i in range(1,2*k))
                else:
                    p[2*k,2*k]+=1
                    p.update((i,i+2) for i in sorted(X))
                    q[2*k,2*k+1]+=1
                    q.update((i,i) for i in sorted(X))
                def margins(tab):
                    return [[sum(v for e,v in tab.items() if e[z]==i)
                             for i in range(1,n+1)] for z in [0,1]]
                def reward(tab,Z):
                    return sum(v for (l,u),v in tab.items() if set(range(l,u+1))<=Z)
                T = sum(p.values())
                assert T==sum(q.values())
                assert all(1<=i<=j<=n and j-i<h for i,j in list(p)+list(q))
                assert len(X)==len(Y)==k
                a,b = margins(p)
                a2,b2 = margins(q)
                d = F(sum(abs(x-y) for x,y in zip(a+b,a2+b2)),T)
                assert d==F(4*k if h==1 else 2,T)
                assert max(b2)==B and reward(q,X)==k*B
                # The right-endpoint bound alone proves X optimal under q's margins:
                # at most k selected endpoints, each of mass at most B. With h>=3
                # also check X's score cannot change by re-pairing. Cuts at each
                # odd i have equal cumulative masses, so that block must be [i,i].
                for i in X:
                    assert sum(a2[:i])==sum(b2[:i]) and sum(a2[:i-1])==sum(b2[:i-1])
                diff = F(reward(p,Y)-reward(p,X),T)
                assert diff==[1,k,k+1][h-1]*d/2
                if k<=4:
                    vals = [reward(q,{j+1 for j in range(n) if x>>j&1})
                            for x in range(1<<n) if x.bit_count()<=k]
                    assert max(vals)==reward(q,X)
                    exhaustive+=len(vals)
                checked+=1
                if k==3 and B==1:
                    samples.append(dict(k=k,n=n,h=h,X=sorted(X),Y=sorted(Y),
                        p=[[*e,v] for e,v in p.items()],q=[[*e,v] for e,v in q.items()],
                        D=str(d),change=str(diff)))
    return dict(checked=checked,choices_for_q=exhaustive,samples_1based=samples)


def certificate_test():
    data = dict(start_mass=[2,1,1],end_mass=[1,1,2],costs=[1,1,1],max_items=2,width=2)
    out,cert = project(data,3)
    assert verify_projection(data,cert)==out
    failures=0
    for name,bad in [
        ('l1_coefficient','1/2'),('l1_mass_error','0'),('loss_error_bound','1'),
        ('cumulative_floor_l1','2/3'),('rounds',0),('rounds',True),('rounds',4),
        ('resolution',True),('resolution',1),('dual_potential',[0]*8),
        ('dual_potential',cert['dual_potential'][:-1]),
        ('rounded_witness',[[1.,1,1],[2,2,1],[3,3,1]]),
        ('rounded_witness',[[True,1,1],[2,2,1],[3,3,1]]),
        ('rounded_witness',[[1,1,True],[2,2,1],[3,3,1]]),
        ('rounded_witness',[[1,1,1],[2,2,1],[3,3,1],[1,1,1]]),
        ('rounded_witness',[[1,3,1],[2,2,1],[3,3,1]]),
        # Feasible but suboptimal projection under the original dual potential.
        ('rounded_witness',[[1,1,1],[1,2,1],[2,3,1]])]:
        try:
            verify_projection(data,dict(cert,**{name:bad}))
        except ValueError:
            failures+=1
        else:
            raise AssertionError((name,bad))
    cases=0
    for h,k in product(range(1,7),range(6)):
        ins=dict(data,start_mass=[20,1,1],end_mass=[20,1,1],width=h,max_items=k)
        s=Domain.parse(ins)
        c=0 if not k else 1 if h==1 else min(k,3)+int(h>2)
        assert error_coefficient(s)==F(c,2)
        for d in [F(0),F(1,100),F(1,2),F(2),F(4)]:
            assert error_bound(s,d)==min(1,d*c/2)
            cases+=1
        floor,eta=quantize(ins,4)
        delta=sum(abs(F(i,22)-F(j,4)) for key in ('start_mass','end_mass')
                  for i,j in zip(ins[key],floor[key]))
        assert eta==min(1,c*delta/2)
        new,proof=project(ins,4)
        assert verify_projection(ins,proof)==new
        assert F(proof['loss_error_bound'])==min(1,c*F(proof['l1_mass_error'])/2)
    return dict(corruptions_rejected=failures,coefficient_tests=cases)


def graph_test():
    import network
    from direct import direct
    rng = Random(357147)
    tally = Counter()
    max_error = 0.
    for ix in range(198):
        n = 1+ix%6
        h = rng.randint(1,n)
        T = rng.randint(1,4)
        cuts = [c for c in range(1,n) if rng.randrange(5)==0]
        alphabet = cells(n,h,cuts)
        def margins(tab):
            return tuple(histogram([e[k] for e in tab],n) for k in [0,1])
        a,b = margins(rng.choices(alphabet,k=T))
        if ix>=150:
            n = 5+ix%2
            h = rng.randint(3,n)
            cuts = [3] if ix%3==0 else []
            alphabet = cells(n,h,cuts)
            T=4
            a,b=margins([(0,1),(1,2)]+rng.choices(alphabet,k=2))
        costs = rng.choices(range(4),k=n)
        K,W = rng.randint(0,n),rng.randint(0,sum(costs))
        if ix>=150:
            K,W=rng.randint(2,n-1),sum(costs)
        data = dict(start_mass=a,end_mass=b,costs=costs,max_items=K,
                    max_cost=W,break_after=cuts,width=h)
        s = Domain.parse(data)
        choices = [x for x in range(1<<n) if x.bit_count()<=K
                   and sum(cost for i,cost in enumerate(costs) if x>>i&1)<=W]
        tables = [tab for tab in cwr(alphabet,T) if margins(tab)==(a,b)]
        exp_d = Counter((0,tuple(e for e in alphabet if mask(e)&x==mask(e))) for x in choices)
        exp_a = Counter((sum(mask(e)&x==mask(e) for e in tab),tab)
                        for tab in tables for x in choices)
        for attack,reference,tag in [(False,exp_d,'defense_paths'),(True,exp_a,'attack_paths')]:
            graph = network._graph(s,attack,350000)
            outgoing = defaultdict(list)
            for u,v,gain,z in graph.edges:
                part = []
                for f,q in z:
                    r,d = divmod(f,h)
                    part.extend([(r-d,r)]*q)
                outgoing[u].append((v,gain,part))
            actual = Counter()
            def visit(u,score,used):
                if u==graph.sink:
                    actual[score,tuple(sorted(used))] += 1
                for v,delta,part in outgoing[u]:
                    visit(v,score+delta,used+part)
            visit(graph.source,0,[])
            assert actual==reference
            tally[tag] += sum(actual.values())
        # At a fixed strategy enumerate all feasible integer tables and rivals.
        fixed = [dict(probability=str(F(1,len(choices))),
                      selected=[i+1 for i in range(n) if x>>i&1]) for x in choices]
        truth = F(0)
        for tab in tables:
            vals = [sum(mask(e)&x==mask(e) for e in tab) for x in choices]
            truth = max(truth,(max(vals)-F(sum(vals),len(vals)))/T)
        residual = abs(direct(data,fixed)-float(truth))
        residual2 = abs(network.solve(data)['normalized_value']-direct(data))
        assert max(residual,residual2)<1e-7
        max_error = max(max_error,residual,residual2)
        tally['instances'] += 1
        tally['ambiguous_instances'] += int(len(tables)>1)
    assert tally['ambiguous_instances']>=48
    return dict(tally=dict(tally),max_error=max_error)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run without -O')
    parser=argparse.ArgumentParser()
    parser.add_argument('--network',action='store_true')
    args=parser.parse_args()
    results = dict(certificate=certificate_test(),projection=projection_test(),
                   paths=path_test(),tightness=sharp_examples())
    if args.network:
        results['graphs']=graph_test()
    print(json.dumps(results,indent=2))
