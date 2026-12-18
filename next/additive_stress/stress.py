"""Offline adversarial tests of additive/scheme.py and additive/polish.py.

No third-party dependencies. Efficiency observations use a single process.
"""
from __future__ import annotations
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from time import perf_counter
from random import Random
import argparse
import json
import math
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'additive'))
import scheme
import flex
from polish import refine
import solve as wide

# Start and end digits list one-based positions, not vectors.
TEMPLATES = {3:("1111222","1222333",1),
             4:("112344","234456",2),
             5:("122345","224566",3),
             6:("112244","244566",3)}


def instance(h,d,variant=0,bits=128):
    """d segments with a single shared budget. Small residual costs vary by doc."""
    a,b,k=TEMPLATES[h]
    g=max(map(int,b))
    x=[a.count(str(i)) for i in range(1,g+1)]
    y=[b.count(str(i)) for i in range(1,g+1)]
    start,end,costs=[],[],[]
    rng=Random(819143+1000*h+10*d+variant)
    unit=1<<bits
    for i in range(d):
        flip=(i+variant)%2==1
        u,v=(y[::-1],x[::-1]) if flip else (x,y)
        start.extend(u)
        end.extend(v)
        costs.extend([unit+rng.randrange(1,10) for _ in range(g)])
    K=d*k
    if h==3 and variant==0:
        # Keep only the first two actions when there is a single document.
        costs=[unit+t for i in range(d) for t in ((1,2,9) if i%2==0 else (9,2,1))]
    extra=(2 if h==3 and variant==0 else [6,5,4,7][variant%4])*K
    return dict(start_mass=start,end_mass=end,costs=costs,max_items=K,
                max_cost=K*unit+extra,width=h,break_after=list(range(g,g*d,g)))


def masks(data):
    n=len(data['costs'])
    for j in range(data['max_items']+1):
        for s in combinations(range(n),j):
            if sum(data['costs'][i] for i in s)<=data['max_cost']:
                yield sum(1<<i for i in s)


def bitmask(ids):
    return sum(1<<(i-1) for i in ids)


def interval(i,j):
    return (1<<(j+1))-(1<<i)


def score(tab,x):
    return sum(v for mask,v in tab if mask & x==mask)


def tabulate(data):
    """All feasible matchings per document, via independent unit assignments."""
    start,end=data['start_mass'],data['end_mass']
    pieces=[]
    i=0
    for j in data['break_after']+[len(start)]:
        left=[k for k in range(i,j) for _ in range(start[k])]
        pool=end.copy()
        acc={}
        def walk(pos,buf):
            if pos==len(left):
                acc[tuple(sorted(Counter(buf).items()))]=None
                return
            l=left[pos]
            for r in range(l,min(j,l+data['width'])):
                if pool[r]:
                    pool[r]-=1
                    walk(pos+1,buf+[interval(l,r)])
                    pool[r]+=1
        walk(0,[])
        pieces.append(list(acc))
        i=j
    return [sum(row,()) for row in product(*pieces)]


def exact(data):
    verified=wide.solve(data,warm=True)
    assert verified['optimal']
    wide.verify(verified)
    mass=sum(data['start_mass'])
    opt=Q(verified['bounds_normalized'][0])
    return opt,verified


def characterize(data):
    tables=tabulate(data)
    actions=list(masks(data))
    m=sum(data['start_mass'])
    scores=[[score(t,x) for x in actions] for t in tables]
    maxima=list(map(max,scores))
    pure=Q(min(max(b-z for b,z in zip(maxima,col)) for col in zip(*scores)),m)
    opt,report=exact(data)
    assert opt<=pure
    # Establish both sides of the exact reference directly from the enumerated game.
    idx={x:i for i,x in enumerate(actions)}
    pi=[(Q(r['probability']),idx[bitmask(r['selected'])]) for r in report['selection']]
    assert max(b-sum(p*row[i] for p,i in pi) for b,row in zip(maxima,scores))==m*opt
    def key(blocks):
        return tuple(sorted((interval(i-1,j-1),v) for i,j,v in blocks))
    ti={t:i for i,t in enumerate(tables)}
    sigma=[(Q(r['probability']),ti[key(r['intervals'])]) for r in report['opponent']]
    assert min(sum(p*(maxima[i]-scores[i][j]) for p,i in sigma)
               for j in range(len(actions)))==m*opt

    def validate(certificate):
        witness=certificate['witness']
        nx=sum(t['count'] for t in witness['choices'])
        na=sum(t['count'] for t in witness['scenarios'])
        if 'L' in certificate:
            assert nx==na==certificate['L']**2
        else:
            assert (nx,na)==(certificate['bounds']['choice_units'],certificate['bounds']['scenario_units'])
        mix=[(item['count'],idx[bitmask(item['selected'])]) for item in witness['choices']]
        opp=[(item['count'],ti[key(item['table'])],idx[bitmask(item['rival'])])
             for item in witness['scenarios']]
        hi=Q(max(nx*b-sum(cnt*row[i] for cnt,i in mix)
                 for b,row in zip(maxima,scores)),nx*m)
        lo=Q(min(sum(cnt*(scores[i][k]-scores[i][j]) for cnt,i,k in opp)
                 for j in range(len(actions))),na*m)
        assert lo<=opt<=hi
        assert lo==Q(certificate['bounds']['projected_lower_raw'])
        assert hi==Q(certificate['bounds']['projected_loss'])
    def support_test(r,s,f):
        wi=r['witness']
        cols=[idx[bitmask(item['selected'])] for item in wi['choices']]
        rows=[(ti[key(item['table'])],idx[bitmask(item['rival'])]) for item in wi['scenarios']]
        original,polished=r['bounds'],s['bounds']
        old_lo=Q(original['projected_lower_raw'])
        old_hi=Q(original['projected_loss'])
        fixed_lo=Q(polished['projected_lower_raw'])
        fixed_hi=Q(polished['projected_loss'])
        N=r['L']**2
        cap=max(16,4*N)
        if max(len(cols),len(rows))>16:
            assert f['witness']==wi
            return {}
        payoff=[[m+scores[i][j]-scores[i][x] for x in cols] for i,j in rows]
        _,pi,sigma=wide.equilibrium(payoff)
        def denominators(p):
            return math.lcm(*(q.denominator for q in p))
        def apportioned(p):
            c=[int(v*N) for v in p]
            ids=sorted(range(len(c)),key=lambda j:(-(p[j]*N%1),j))
            for i in ids[:N-sum(c)]:
                c[i]+=1
            return [Q(a,N) for a in c]
        def upper(p):
            den=denominators(p)
            v=[(int(u*den),i) for u,i in zip(p,cols) if u]
            return Q(max(z*den-sum(q*row[i] for q,i in v)
                         for z,row in zip(maxima,scores)),den*m)
        def lower(p):
            den=denominators(p)
            v=[(int(u*den),i,j) for u,(i,j) in zip(p,rows) if u]
            return Q(min(sum(q*(scores[i][j]-scores[i][k]) for q,i,j in v)
                         for k in range(len(actions))),den*m)
        assert fixed_lo==max(old_lo,lower(apportioned(sigma)))
        assert fixed_hi==min(old_hi,upper(apportioned(pi)))
        dx,dy=map(denominators,(pi,sigma))
        a,b=upper(pi),lower(sigma)
        lo=max(fixed_lo,b) if dy<=cap else fixed_lo
        hi=min(fixed_hi,a) if dx<=cap else fixed_hi
        assert lo<=opt<=hi
        assert hi==Q(f['bounds']['projected_loss']) and lo==Q(f['bounds']['projected_lower_raw'])
        assert f['bounds']['choice_units']==(dx if dx<=cap and (a<fixed_hi or (a==fixed_hi and dx<N)) else N)
        assert f['bounds']['scenario_units']==(dy if dy<=cap and (b>fixed_lo or (b==fixed_lo and dy<N)) else N)
        report=dict(denoms=[dx,dy],over_cap=[dx>cap,dy>cap])
        if hi>lo:
            restrict_def=sorted(set(tuple(z-row[j] for j in cols)
                                    for row,z in zip(scores,maxima)))
            restrict_atk=sorted(set(tuple(m+scores[i][j]-scores[i][k] for i,j in rows)
                                    for k in range(len(actions))))
            dval=wide.equilibrium(restrict_def)[0]/m
            aval=wide.equilibrium(list(zip(*restrict_atk)))[0]/m-1
            assert aval<=opt<=dval
            report.update(defender_floor=str(dval),attacker_ceiling=str(aval),
                          missing_defense=dval>opt,missing_attack=aval<opt)
        return report
    return dict(mass=m,pure=str(pure),opt=str(opt),gain=str(pure-opt),den=(opt*m).denominator,
                choices=len(actions),tables=len(tables),support=len(pi)),validate,support_test


def evaluate(data,L,M=None):
    m=sum(data['start_mass']) if M is None else M
    start=perf_counter()
    r=scheme.solve(data,m,L)
    t1=perf_counter()
    scheme.check(r)
    saved=deepcopy(r)
    step=perf_counter()
    s=refine(r)
    t2=perf_counter()
    scheme.check(s)
    assert saved==r
    before=Q(r['bounds']['empirical_gap'])
    after=Q(s['bounds']['empirical_gap'])
    assert before>=after
    a,b=map(len,(r['witness']['choices'],r['witness']['scenarios']))
    if max(a,b)>16:
        assert r==s
    row=dict(L=L,raw=str(before),polished=str(after),support=[a,b],
             bypass=max(a,b)>16,raw_loss=r['bounds']['projected_loss'],
             loss=s['bounds']['projected_loss'],
             solve_s=round(t1-start,4),refine_s=round(t2-step,4))
    t3=perf_counter()
    f=flex.adapt(r)
    row['flex_s']=round(perf_counter()-t3,4)
    flex.check(f)
    assert r==saved and f['count_cap']==max(16,4*L**2)
    fb=f['bounds']
    assert Q(fb['projected_loss'])<=Q(row['loss'])
    assert Q(fb['projected_lower_raw'])>=Q(s['bounds']['projected_lower_raw'])
    assert Q(fb['gap'])<=after
    row.update(flex=fb['gap'],flex_loss=fb['projected_loss'],units=[fb['choice_units'],fb['scenario_units']])
    return row,r,s,f


def short_tests():
    reports=[]
    excluded=[]
    for h,d,u in product(range(3,7),[1,2],range(4)):
        data=instance(h,d,u)
        ref,validate,support_test=characterize(data)
        key=f"h{h}d{d}u{u}"
        if Q(ref['gain'])==0:
            excluded.append(key)
            continue
        assert Q(ref['gain'])>0 and ref['support']>1
        rows=[]
        for L in (3,4,5,6,8,10,12):
            row,r,s,f=evaluate(data,L)
            validate(r)
            validate(s)
            validate(f)
            m=ref['mass']
            den=ref['den']
            lower=Q(s['bounds']['projected_lower_raw'])
            high=Q(s['bounds']['projected_loss'])
            unit=m*L*L
            assert (lower*unit).denominator==(high*unit).denominator==1
            obstruction=L*L%den!=0
            assert not obstruction or Q(row['polished'])>=Q(1,unit)
            row.update(obstructed=obstruction,excess=str(high-Q(ref['opt'])))
            row.update(support_test(r,s,f))
            row['flex_excess']=str(Q(row['flex_loss'])-Q(ref['opt']))
            rows.append(row)
        n=len(data['costs'])
        k=data['max_items']
        reports.append(dict(id=key,h=h,docs=d,variant=u,n=n,K=k,reference=ref,
                            active_cap=ref['choices']<sum(math.comb(n,i) for i in range(k+1)),
                            runs=rows))
        print('short',key,ref['gain'],[a['polished'] for a in rows],flush=True)
    return dict(excluded_no_gain=excluded,retained=reports)


def run_medium():
    samples=[]
    for h,d,u in [(3,8,1),(4,4,2),(5,4,0),(6,4,1),(6,5,1)]:
        data=instance(h,d,u)
        rows=[]
        for L in (4,6,8):
            row,r,s,f=evaluate(data,L)
            # Measure the peak for the same train + post-check as the solver.
            g=scheme.Game(data)
            witness=scheme.distributions(g,*scheme.train(g,L,2*L))
            assert witness==r['witness']
            scheme.gap(g,witness,L*L)
            row.update(peak_entries=g.peak_states,peak_pending=g.max_pending,
                       positive_lower=Q(s['bounds']['projected_lower_raw'])>0)
            rows.append(row)
            print('medium',h,d,L,row['support'],row['raw'],row['polished'],g.peak_states,
                  row['solve_s'],flush=True)
        samples.append(dict(h=h,docs=d,variant=u,n=len(data['costs']),K=data['max_items'],runs=rows))
    return samples


def perturb(data,bits):
    """FIFO units become almost equal integer weights. Only the endpoints are used."""
    assert not data['break_after']
    p=[i for i,x in enumerate(data['start_mass']) for _ in range(x)]
    q=[j for j,x in enumerate(data['end_mass']) for _ in range(x)]
    a,b=[0]*len(data['costs']),[0]*len(data['costs'])
    for i,j,w in zip(p,q,[2,5,11,3,7,13,17]):
        assert 0<=j-i<data['width']
        a[i]+=(1<<bits)+w
        b[j]+=(1<<bits)+w
    return dict(data,start_mass=a,end_mass=b)


def vertex_tables(data):
    """Every transportation vertex has acyclic positive support.

    Repeatedly delete a leaf: its incident edge saturates one of the two
    remaining endpoint capacities. Branch over legal saturated edges,
    deduplicate at each residual, and avoid any dependence on total mass.
    """
    assert not data['break_after']
    n=len(data['costs'])
    @lru_cache(None)
    def visit(a,b):
        if not any(a):
            return ((),)
        out=set()
        for i in range(n):
            if not a[i]:
                continue
            for j in range(i,min(n,i+data['width'])):
                v=min(a[i],b[j])
                if not v:
                    continue
                x,y=list(a),list(b)
                x[i]-=v
                y[j]-=v
                cell=interval(i,j),v
                for other in visit(tuple(x),tuple(y)):
                    out.add(tuple(sorted(other+(cell,))))
        return tuple(sorted(out))
    tables=visit(tuple(data['start_mass']),tuple(data['end_mass']))
    visit.cache_clear()
    return tables


def perturbed_tests():
    results=[]
    for h,bits in product(range(3,7),[8,40]):
        original=instance(h,1,0)
        data=perturb(original,bits)
        tables=vertex_tables(data)
        acts=list(masks(data))
        idx={x:i for i,x in enumerate(acts)}
        matrix=[]
        for tab in tables:
            v=[score(tab,x) for x in acts]
            best=max(v)
            matrix.append([best-y for y in v])
        mass=sum(data['start_mass'])
        value,defense,attack=wide.equilibrium(matrix)
        assert sum(defense)==sum(attack)==1 and min(defense+attack)>=0
        assert max(sum(p*v for p,v in zip(defense,r)) for r in matrix)==value
        assert min(sum(p*v for p,v in zip(attack,r)) for r in zip(*matrix))==value
        opt=value/mass
        pure=Q(min(map(max,zip(*matrix))),mass)
        assert 0<opt<pure
        rows=[]
        M=sum(original['start_mass'])
        for L in (6,10,12):
            row,r,s,f=evaluate(data,L,M)
            assert scheme.verify_projection(data,s['projection'])==original
            for name,report in [('raw',r),('polished',s),('flex',f)]:
                strategies=[(a['count'],idx[bitmask(a['selected'])])
                            for a in report['witness']['choices']]
                units=sum(c for c,j in strategies)
                loss=Q(max(sum(c*y[j] for c,j in strategies) for y in matrix),units*mass)
                lo,hi=map(Q,report['bounds']['original_value_bounds'])
                assert lo<=opt<=loss<=hi
                row[name+'_original']=dict(loss=str(loss),excess=str(loss-opt),
                                    certified=report['bounds']['additive_error_at_most'])
            rows.append(row)
        results.append(dict(h=h,bits=bits,T=mass,M=M,tables=len(tables),opt=str(opt),pure=str(pure),
                            D=r['projection']['l1_mass_error'],runs=rows))
    return results


def independent_scores(data,pi,sigma):
    """Local exhaustive payoffs, followed only by a shared-budget convolution.

    pi entries are (probability,global mask), sigma entries are (probability,
    table as one-based triples, global rival mask). No additive or wide DP.
    """
    cap,K=data['max_cost'],data['max_items']
    assert sum(q for q,_ in pi)==1 and all(q>=0 for q,_ in pi)
    assert sum(q for q,_,_ in sigma)==1 and all(q>=0 for q,_,_ in sigma)
    n=len(data['costs'])
    for x in [x for _,x in pi]+[x for _,_,x in sigma]:
        assert 0<=x<1<<n and x.bit_count()<=K
        assert sum(c for j,c in enumerate(data['costs']) if x>>j&1)<=cap
    pieces=[]
    left=0
    for right in data['break_after']+[n]:
        local=dict(start_mass=data['start_mass'][left:right],end_mass=data['end_mass'][left:right],
                   break_after=[],width=data['width'])
        tables=[tuple((mask<<left,m) for mask,m in t) for t in tabulate(local)]
        assert len(tables)==14 and right-left==6
        slices=[]
        for p,tab,x in sigma:
            assert all(not i<=left<j and not i<=right<j for i,j,_ in tab)
            a=tuple(sorted((interval(i-1,j-1),v) for i,j,v in tab if left<i<=right))
            assert a in tables
            slices.append((p,a,x))
        exp=[sum(p*score(t,x) for p,x in pi) for t in tables]
        options=[]
        for y in range(1<<(right-left)):
            cost=sum(data['costs'][left+j] for j in range(right-left) if y>>j&1)
            z=y<<left
            best=max(score(t,z)-e for t,e in zip(tables,exp))
            worst=sum(p*(score(t,x)-score(t,z)) for p,t,x in slices)
            options.append((y.bit_count(),cost,best,worst))
        pieces.append(options)
        left=right
    # Global attacks maximize regret. The best fixed response to sigma minimizes
    # expected regret. Both optimizations may use different local actions.
    states={(0,0):(Q(0),Q(0))}
    for items in pieces:
        nxt={}
        for (oldk,oldc),(u,l) in states.items():
            for k,c,hi,lo in items:
                key=oldk+k,oldc+c
                if key[0]>K or key[1]>cap:
                    continue
                new=u+hi,l+lo
                if key in nxt:
                    a,b=nxt[key]
                    new=max(a,new[0]),min(b,new[1])
                nxt[key]=new
        states=nxt
    m=sum(data['start_mass'])
    return min(l for _,l in states.values())/m,max(u for u,_ in states.values())/m


def medium_certificate(write=False,cached=None):
    p=HERE/'medium_certificate.json'
    data=instance(5,4,0)
    if write:
        report=scheme.solve(data,24,8)
        p.write_bytes((json.dumps(report,separators=(',',':'))+'\n').encode())
    r=json.loads(p.read_bytes())
    assert r['input']==data and r['L']==8 and r['grid']==16
    assert r['projection']['l1_mass_error']=='0' and r['projection']['resolution']==24
    assert sum(data['start_mass'])==sum(data['end_mass'])==24
    if cached is None:
        scheme.check(r)
    w=r['witness']
    pi=[(Q(a['count'],64),bitmask(a['selected'])) for a in w['choices']]
    sigma=[(Q(a['count'],64),a['table'],bitmask(a['rival'])) for a in w['scenarios']]
    lo,hi=independent_scores(data,pi,sigma)
    assert [lo,hi]==list(map(Q,r['bounds']['original_value_bounds']))==[Q(23,512),Q(19,256)]
    pure=[1,2,3,4,5,6,7,8,9,11,14,23]
    _,value=independent_scores(data,[(Q(1),bitmask(pure))],sigma)
    assert value==Q(math.ceil(24*lo),24)==Q(1,12)
    if cached is None:
        exact_v,report=exact(data)
    else:
        exact_v=Q(cached['exact_mixed'])
        report=dict(selection=cached['exact_strategy'],opponent=cached['exact_opponent'],
                    rounds=cached['exact_rounds'])
    opt_pi=[(Q(t['probability']),bitmask(t['selected'])) for t in report['selection']]
    opt_sigma=[(Q(t['probability']),t['intervals'],bitmask(t['rival'])) for t in report['opponent']]
    low,high=independent_scores(data,opt_pi,opt_sigma)
    assert low==high==exact_v==Q(1,16)
    return dict(pure_choice=pure,pure_opt=str(value),raw_lower=str(lo),raw_upper=str(hi),
                raw_gain=str(value-hi),exact_mixed=str(exact_v),exact_gain=str(value-exact_v),
                exact_rounds=report['rounds'],exact_strategy=report['selection'],
                exact_opponent=report['opponent'])


def cap_example():
    # K=1 and only actions 1,2 need consideration. Put z in [2,2].
    # As z moves from 0 to 67 the extremal rows are [0,22] and [45,0].
    data=dict(start_mass=[89,67,0],end_mass=[22,67,67],costs=[1,2,4],
              max_items=1,max_cost=2,width=3,break_after=[])
    rows=[]
    optimum=Q(22*45,67*156)
    for L in (4,6):
        row,r,s,f=evaluate(data,L)
        assert row['support']==[2,2]
        assert f['count_cap']==4*L*L
        probabilities={tuple(t['selected']):Q(t['count'],row['units'][0])
                       for t in f['witness']['choices']}
        assert set(probabilities)=={(1,),(2,)}
        u=max(22*probabilities[2,],45*probabilities[1,])/156
        assert u==Q(row['flex_loss']) and u>=optimum
        assert row['flex']==('17/2496' if L==4 else '0')
        assert row['units']==([16,16] if L==4 else [67,67])
        rows.append(row)
    return dict(optimum=str(optimum),runs=rows)


def cost_test():
    # Scale *all* costs and the shared cap by the same positive power of two.
    # The cost order of every pair of partial paths is unchanged.
    base=instance(6,3,1,bits=8)
    rows=[]
    reference=None
    for shift in (0,120,504,2040):
        data=dict(base,costs=[v<<shift for v in base['costs']],max_cost=base['max_cost']<<shift)
        times=[]
        for _ in range(3):
            t=perf_counter()
            game=scheme.Game(data)
            w=scheme.distributions(game,*scheme.train(game,4,8))
            lo,hi=scheme.gap(game,w,16)
            times.append(round(perf_counter()-t,4))
            key=(w,lo,hi,game.peak_states,game.max_pending)
            if reference is None:
                reference=key
            assert key==reference
        rows.append(dict(bits=max(data['costs']).bit_length(),peak=game.peak_states,
                         gap=str(hi-lo),train_gap_s=times))
    return rows


def describe(short):
    rows=[(case,w) for case in short for w in case['runs']]
    def count(condition):
        return sum(bool(condition(c,x)) for c,x in rows)
    def closed(field):
        return count(lambda c,x:Q(x[field])==0)
    return dict(instances=len(short),runs=len(rows),raw_closed=closed('raw'),
                polished_closed=closed('polished'),flex_closed=closed('flex'),
                denominator_blocked=count(lambda c,x:x['obstructed']),
                one_unit_gap_blocked=count(lambda c,x:x['obstructed'] and
                    Q(x['polished'])==Q(1,c['reference']['mass']*x['L']**2)),
                bypass=count(lambda c,x:x['bypass']),
                bypass_not_blocked=count(lambda c,x:x['bypass'] and not x['obstructed']),
                unsupported_defense=count(lambda c,x:x.get('missing_defense')),
                unsupported_attack=count(lambda c,x:x.get('missing_attack')),
                supported_but_open=count(lambda c,x:x.get('missing_defense') is False
                                         and not x['missing_attack']),
                flex_closed_blocked=count(lambda c,x:x['obstructed'] and x['flex']=='0'),
                two_different_totals=count(lambda c,x:x['units'][0]!=x['units'][1]),
                strict_polish=count(lambda c,x:Q(x['polished'])<Q(x['raw'])),
                strict_flex=count(lambda c,x:Q(x['flex'])<Q(x['polished'])),
                raw_beats_pure=count(lambda c,x:Q(x['raw_loss'])<Q(c['reference']['pure'])),
                polished_beats_pure=count(lambda c,x:Q(x['loss'])<Q(c['reference']['pure'])),
                flex_beats_pure=count(lambda c,x:Q(x['flex_loss'])<Q(c['reference']['pure'])))


def summary(out):
    cases=out['short']['retained']
    p=[r for a in out['perturbed'] for r in a['runs']]
    m=[r for a in out['medium'] for r in a['runs']]
    assert len(cases)+len(out['short']['excluded_no_gain'])==32
    return dict(all=describe(cases),active_cap=describe([c for c in cases if c['active_cap']]),
                medium=dict(runs=len(m),closed=sum(r['flex']=='0' for r in m),
                            bypass=sum(r['bypass'] for r in m),
                            peak_entries=max(r['peak_entries'] for r in m)),
                perturbation=dict(runs=len(p),flex_closed=sum(r['flex']=='0' for r in p),
                    closed_but_suboptimal=sum(r['flex']=='0' and Q(r['flex_original']['excess'])>0 for r in p)))


def without_times(obj):
    if isinstance(obj,list):
        return [without_times(x) for x in obj]
    if isinstance(obj,dict):
        return {k:without_times(v) for k,v in obj.items() if not k.endswith('_s')}
    return obj


def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--medium-only',action='store_true')
    args=parser.parse_args()
    path=HERE/'results.json'
    if args.medium_only:
        stored=json.loads(path.read_bytes())['medium_example']
        verified=medium_certificate(cached=stored)
        assert stored==verified
        print('PASS independent document enumeration', {k:v for k,v in verified.items()
              if k not in ('exact_strategy','exact_opponent')})
        return
    out=dict(medium_example=medium_certificate(write=args.write),
             short=short_tests(),perturbed=perturbed_tests(),medium=run_medium(),
             cap_example=cap_example(),cost_bits=cost_test())
    report=dict(summary=summary(out),**out)
    if args.write:
        path.write_bytes((json.dumps(report,indent=2)+'\n').encode())
    else:
        assert without_times(report)==without_times(json.loads(path.read_bytes()))
    print('PASS',report['summary'])


if __name__=='__main__':
    main()
