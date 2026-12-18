"""Exact field confirmations with a bound on the number of common edits.

Unlike a fixed pair of drafts, unresolved private changes are independent.
A positive answer confirms the nominal local equation, but the field remains
editable by a later common instruction.
"""
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from .confirm import (_prices,_solve,_SOURCE,_SINK,minimum_confirmations,
                      Challenge,Confirmation,verify)
from .marked import _encode


class PartialAccess(ValueError):
    """A sufficient access condition for the fast exact algorithm fails."""


def _limit(k):
    if type(k) is not int or k<0:
        raise ValueError("the number of shared actions must be a nonnegative integer")


def _tail(cat):
    """Shortest pure shared continuation after each site, including zero hops."""
    suffix={j:() for j in cat._order if cat._readout[j]}
    for j in reversed(cat._order):
        if j not in suffix:
            continue
        for a in cat._bysite[j]:
            if a.private:
                continue
            for i,_ in cat._arcs[a.key]:
                if i not in suffix or len(suffix[j])+1<len(suffix[i]):
                    suffix[i]=(a.key,)+suffix[j]
    return suffix


def _forced(cat,price,k):
    # A predecessor need only admit one shared option with nonzero start.
    # The condition can be skipped for disconnected, already forced, or
    # exactly-at-budget terminal private sites.
    tail=_tail(cat)
    starts={a.site:a.key for a in cat.actions if not a.private and a.at_base!=cat._base[a.site]}
    must={}
    for j in price:
        if j not in tail or len(tail[j])>k:
            continue
        missed=set()
        for a in cat._bysite[j]:
            if not a.private:
                continue
            if a.at_base!=cat._base[j]:
                must[j]=(a.key,)+tail[j]
                break
            if len(tail[j])==k:
                continue
            for i,_ in cat._arcs[a.key]:
                if i in starts:
                    must[j]=(starts[i],a.key)+tail[j]
                    break
                missed.add(i)
            if j in must:
                break
        if j not in must and missed:
            raise PartialAccess("cannot activate predecessors individually: "+", ".join(sorted(missed)))
    return tail,must


def _challenge(cat,amount,keys,k):
    w=cat.cheapest(available=keys,max_shared=k)
    if w is None:
        raise ArithmeticError("invalid path")
    return Challenge(amount,w.chain)


def minimum_with_budget(cat,k,*,costs=None):
    """Polynomial exact case. Raises PartialAccess if its hypothesis fails.

    All sites accepting two distinct shared absolute values suffice. A smaller
    menu may suffice as well. The endpoints k=0 and k>=number of shared sites
    need no such assumption.
    """
    _limit(k)
    if k>=len({a.site for a in cat.actions if not a.private}):
        return minimum_confirmations(cat,costs=costs)
    price=_prices(cat,costs)
    tail,must=_forced(cat,price,k)
    caps,labels={},{}
    big=1+sum(price.values(),F())
    def arc(u,v,capacity=big,action=None):
        if (u,v) not in caps:
            caps[u,v]=capacity
            if action is not None:
                labels[u,v]=action
    leave=price.keys()-must.keys()
    for j in cat._order:
        if j not in leave:
            continue
        arc((j,0),(j,1),price[j])
        if j in tail and len(tail[j])==k:
            arc((j,1),_SINK)
        for a in cat._bysite[j]:
            if not a.private:
                continue
            if a.at_base!=cat._base[j]:
                arc(_SOURCE,(j,0),action=a.key)
            for i,_ in cat._arcs[a.key]:
                if i in leave:
                    arc((i,1),(j,0),action=a.key)
    value,reach,paths=_solve(caps)
    ask=set(must)|{j for j in leave if (j,0) in reach and (j,1) not in reach}
    packing=[_challenge(cat,price[j],must[j],k) for j in sorted(must) if price[j]]
    for amount,path in paths:
        last=path[-1][0][0]
        keys=tuple(labels[p] for p in path if p in labels)+tail[last]
        packing.append(_challenge(cat,amount,keys,k))
    result=Confirmation(tuple(sorted(ask)),value+sum((price[j] for j in must),F()),tuple(packing))
    if not verify(cat,result,costs=price,max_shared=k):
        raise ArithmeticError("bounded proof did not replay")
    return result


@dataclass(frozen=True)
class BudgetBounds:
    fields:tuple[str,...]
    cost:F
    lower:F
    packing:tuple[Challenge,...]
    mode:str
    explored:int=0

    @property
    def exact(self):
        return self.lower==self.cost or self.mode=="exhausted"

    def as_dict(self):
        return dict(Confirmation(self.fields,self.cost,self.packing).as_dict(),
                    lower=_encode(self.lower),mode=self.mode,exact=self.exact,explored=self.explored)


def _layered(cat,price,k):
    """Duplicate a private gate for each possible count of earlier public edits."""
    caps,labels={},{}
    big=(k+1)*sum(price.values(),F())+1
    def arc(u,v,capacity=big,action=None):
        if (u,v) not in caps:
            caps[u,v]=capacity
            if action is not None:
                labels[u,v]=action
    for j in cat._order:
        for h in range(k+1):
            if j in price:
                arc((j,h,"gate"),(j,h,1),price[j])
            if cat._readout[j]:
                arc((j,h,1),_SINK)
            for a in cat._bysite[j]:
                after=h+int(not a.private)
                if after>k:
                    continue
                def dst(flag):
                    return (j,h,"gate") if a.private else (j,after,flag)
                if h==0 and a.at_base!=cat._base[j]:
                    arc(_SOURCE,dst(0),action=a.key)
                for i,_ in cat._arcs[a.key]:
                    for flag in (0,1):
                        arc((i,h,flag),dst(flag),action=a.key)
    value,reach,paths=_solve(caps)
    chosen={j for j in price for h in range(k+1)
            if (j,h,"gate") in reach and (j,h,1) not in reach}
    # Delete redundant fields when possible. This can improve the approximation.
    for j in sorted(chosen,key=lambda i:(-price[i],i)):
        remain=chosen-{j}
        if _uncovered(cat,k,remain) is None:
            chosen=remain
    # Turn the layered flow into a valid packing on the original field prices.
    # No private field occurs twice on a path. At most k+1 copies contribute.
    used=defaultdict(F)
    trials=[]
    for amount,path in paths:
        test=_challenge(cat,amount,[labels[e] for e in path if e in labels],k)
        trials.append(test)
        for key in test.chain:
            a=cat._table[key]
            if a.private:
                used[a.site]+=amount
    factor=max([F(1)]+[v/price[j] for j,v in used.items()])
    if factor>k+1:
        raise ArithmeticError("copy bound exceeded")
    packing=tuple(Challenge(t.amount/factor,t.chain) for t in trials)
    result=BudgetBounds(tuple(sorted(chosen)),sum((price[j] for j in chosen),F()),
                        value/factor,packing,"layered")
    if not verify_bounds(cat,k,result,costs=price):
        raise ArithmeticError("bad layered bounds")
    return result


def _uncovered(cat,k,ask):
    keys=[a.key for a in cat.actions if not (a.private and a.site in ask)]
    return cat.cheapest(max_shared=k,available=keys)


def verify_bounds(cat,k,answer,*,costs=None):
    """Check feasibility and the packed lower bound, even after exact search.

    For an exhausted search whose packing is not tight, optimality needs an
    independent rerun of the finite search. The bracket is directly checkable.
    """
    _limit(k)
    p=_prices(cat,costs)
    if not isinstance(answer,BudgetBounds):
        return False
    try:
        field_set=set(answer.fields)
        if len(field_set)!=len(answer.fields) or not field_set<=p.keys():
            return False
        if sum(p[i] for i in field_set)!=answer.cost or _uncovered(cat,k,field_set) is not None:
            return False
        used=defaultdict(F)
        lower=F()
        for test in answer.packing:
            if not isinstance(test,Challenge) or not isinstance(test.amount,(int,F)) or test.amount<=0:
                return False
            x,y=cat.compare(test.chain)
            priv={cat._table[i].site for i in test.chain if cat._table[i].private}
            if x==y or len(test.chain)-len(priv)>k:
                return False
            lower+=test.amount
            for j in priv:
                used[j]+=test.amount
        return (lower==answer.lower and lower<=answer.cost<=(k+1)*lower and
                all(w<=p[j] for j,w in used.items()))
    except (KeyError,TypeError,ValueError):
        return False


def bounded_confirmations(cat,k,*,costs=None,search_nodes=0):
    """Exact if access permits, otherwise a (k+1)-approximation with bounds.

    For a restricted menu use search_nodes=None for exhaustive branching, or
    pass a positive cap to improve the feasible upper bound within that budget.
    The default never starts an exponential search.
    """
    _limit(k)
    if search_nodes is not None and (type(search_nodes) is not int or search_nodes<0):
        raise ValueError("nonnegative search cap or None required")
    price=_prices(cat,costs)
    try:
        cert=minimum_with_budget(cat,k,costs=price)
        return BudgetBounds(cert.fields,cert.cost,cert.cost,cert.packing,"exact_access")
    except PartialAccess:
        pass
    first=_layered(cat,price,k)
    if first.exact or search_nodes==0:
        return first
    seen=set()
    todo=[(F(),frozenset())]
    fields,upper=first.fields,first.cost
    while todo and upper>first.lower and (search_nodes is None or len(seen)<search_nodes):
        spent,ask=todo.pop()
        if spent>=upper or ask in seen:
            continue
        seen.add(ask)
        trial=_uncovered(cat,k,ask)
        if trial is None:
            fields,upper=tuple(sorted(ask)),spent
            continue
        # Every sufficient extension has to confirm at least one private site
        # in this actual separating test. All site prices are nonnegative.
        sites={cat._table[i].site for i in trial.private}
        for j in sorted(sites,key=lambda i:(-price[i],i)):
            if spent+price[j]<upper:
                todo.append((spent+price[j],ask|{j}))
    result=BudgetBounds(fields,upper,first.lower,first.packing,
        "exhausted" if not todo else "branching",len(seen))
    if not verify_bounds(cat,k,result,costs=price):
        raise ArithmeticError("bad branch bounds")
    return result
