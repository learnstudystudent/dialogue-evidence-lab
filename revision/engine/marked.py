"""Joint search over local alternatives AND shared follow-up instructions.

Exact arithmetic only. A site can receive at most one replacement in a test.
Locations are independent and the union of all possible direct edges is a DAG.
No cross-site exclusion, disjunction, or arbitrary forced bundle is implicit.
"""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction as F
from .linear import compile_linear, _list, _mapping, _name, _order, _q, _validate


@dataclass(frozen=True)
class Action:
    key:str
    site:str
    private:bool
    at_base:F
    parents:tuple[tuple[str,F],...]
    price:F


def replacement(key,site,*,private,at_base,parents=None,price=1):
    """The replacement equals at_base + sum_i parents[i]*(x_i - b_i).

    b is the current nominal solution. An empty parents map is a fixed value.
    private=True applies only on the candidate side. Otherwise both sides use it.
    """
    if type(private) is not bool or _q(price)<0:
        raise ValueError("expected private flag and nonnegative exact price")
    ps=_mapping({} if parents is None else parents)
    terms=tuple(sorted((_name(i),_q(w)) for i,w in ps.items() if _q(w)!=0))
    return Action(_name(key),_name(site),private,_q(at_base),terms,_q(price))


def _encode(x):
    return int(x) if x.denominator==1 else str(x)


@dataclass(frozen=True)
class Example:
    price:F
    private:tuple[str,...]
    shared:tuple[str,...]
    chain:tuple[str,...]
    target:str
    factors:tuple[F,...]
    nominal:tuple[tuple[str,F],...]
    candidate:tuple[tuple[str,F],...]

    def as_dict(self):
        return dict(price=_encode(self.price),private=list(self.private),shared=list(self.shared),
                    chain=list(self.chain),target=self.target,
                    factors=list(map(_encode,self.factors)),
                    nominal={j:_encode(x) for j,x in self.nominal},
                    candidate={j:_encode(x) for j,x in self.candidate})


@dataclass(frozen=True)
class _Path:
    event:Action
    factor:F
    link:"_Path | None"
    cost:F
    length:int
    shared:int
    marked:bool

    @property
    def rank(self):
        # Secondary length is essential with zero-cost replacements.
        return self.cost,self.length


def _checked(a):
    if not isinstance(a,Action) or len(dict(a.parents))!=len(a.parents):
        raise ValueError("use replacement() for every action")
    return replacement(a.key,a.site,private=a.private,at_base=a.at_base,
                       parents=dict(a.parents),price=a.price)


class Catalogue:
    """Search the family of all choices with at most one action per site.

    For a fixed pair of already committed systems, use engine.separator instead.
    """
    def __init__(self,values,parents,targets,actions):
        b,edges,ts=_validate(values,parents,targets,1)
        bysite={i:[] for i in b}
        union={j:dict(ps) for j,ps in edges.items()}
        table={}
        for a in actions:
            a=_checked(a)
            if a.key in table or a.site not in b or any(i not in b for i,_ in a.parents):
                raise ValueError("duplicate action or unknown field")
            bysite[a.site].append(a)
            union.setdefault(a.site,{}).update(a.parents)
            table[a.key]=a
        order=_order(b,union)
        plan=compile_linear(b,edges,order,len(order))
        cols={i:{i:F(1)} for i in b}
        for j,terms in plan.columns:
            cols[j].update(terms)
        # W[f,e] depends on f only through its site, so store one coefficient
        # per possible previous site. Include exact cancellations.
        arcs={}
        for e in table.values():
            delta=dict(e.parents)
            for i,old in edges.get(e.site,{}).items():
                delta[i]=delta.get(i,0)-old
            bysrc={}
            for i,w in delta.items():
                if w:
                    for prev,v in cols[i].items():
                        if bysite[prev]:
                            bysrc[prev]=bysrc.get(prev,0)+v*w
            arcs[e.key]=tuple(sorted((i,w) for i,w in bysrc.items() if w))
        readout={i:[] for i in b}
        for j in ts:
            for i,w in cols[j].items():
                readout[i].append((j,w))
        self._base,self._edges,self._ts,self._order=b,edges,ts,order
        self._table=table
        self._bysite={i:tuple(sorted(seq,key=lambda a:a.key)) for i,seq in bysite.items()}
        self._arcs,self._readout=arcs,readout

    @property
    def actions(self):
        return tuple(self._table.values())

    @property
    def stats(self):
        count=1
        for opts in self._bysite.values():
            count*=len(opts)+1
        return dict(fields=len(self._base),actions=len(self._table),choices=count,
                    site_to_action_arcs=sum(map(len,self._arcs.values())))

    def compare(self,keys):
        """Direct forward evaluation, including cancellation and masking."""
        chosen={}
        for k in _list(keys):
            if k not in self._table:
                raise ValueError("unknown action")
            a=self._table[k]
            if a.site in chosen:
                raise ValueError("one action per field")
            chosen[a.site]=a
        def side(candidate):
            b,y=self._base,{}
            for j in self._order:
                a=chosen.get(j)
                if a is not None and (candidate or not a.private):
                    intercept,ps=a.at_base,a.parents
                else:
                    intercept,ps=b[j],self._edges.get(j,{}).items()
                y[j]=intercept+sum((coef*(y[i]-b[i]) for i,coef in ps),F())
            return {t:y[t] for t in self._ts}
        return side(False),side(True)

    def cheapest(self,*,max_shared=None,available=None):
        """Minimum total price witness or None. Public actions can have price 0.

        With max_shared=k, paths have an extra coordinate for exactly 0..k
        public actions. Without this bound there are two states per site.
        """
        if max_shared is not None and (type(max_shared) is not int or max_shared<0):
            raise ValueError("expected a nonnegative integer shared budget")
        enabled=self._table.keys() if available is None else frozenset(_list(available))
        if enabled-self._table.keys():
            raise ValueError("unknown available option")
        states={}
        best=None
        for site in self._order:
            local={}
            def extend(e,factor,prev):
                public=int(not e.private)+(prev.shared if prev else 0)
                if max_shared is not None and public>max_shared:
                    return
                had=e.private or (prev.marked if prev else False)
                idx=(had,0 if max_shared is None else public)
                label=_Path(e,factor,prev,e.price+(prev.cost if prev else 0),
                            1+(prev.length if prev else 0),public,had)
                if idx not in local or label.rank<local[idx].rank:
                    local[idx]=label
            for e in self._bysite[site]:
                if e.key not in enabled:
                    continue
                start=e.at_base-self._base[site]
                if start:
                    extend(e,start,None)
                for i,weight in self._arcs[e.key]:
                    for path in states[i].values():
                        extend(e,weight,path)
            states[site]=local
            if self._readout[site]:
                for p in local.values():
                    if p.marked and (best is None or p.rank<best[0].rank):
                        best=(p,*self._readout[site][0])
        if best is None:
            return None
        last,t,H=best
        path=last
        events=[]
        factors=[H]
        while path is not None:
            events.append(path.event)
            factors.append(path.factor)
            path=path.link
        events.reverse()
        factors.reverse()
        seq=tuple(a.key for a in events)
        left,right=self.compare(seq)
        diff=F(1)
        for q in factors:
            diff*=q
        if not diff or right[t]-left[t]!=diff:
            raise ArithmeticError("path product failed direct replay")
        return Example(last.cost,tuple(a.key for a in events if a.private),
              tuple(a.key for a in events if not a.private),seq,t,tuple(factors),
              tuple(left.items()),tuple(right.items()))


def dialogue_catalogue(values,parents,draft,targets,alternatives,futures):
    """Construct a catalogue of competing pins or releases and shared commands.

    alternatives and futures are {field: {absolute_value_or_None: cost}}.
    None restores the ORIGINAL equation on that field even if it was pinned.
    An existing pin and a later common overwrite at the same site collapse to
    the latter. Use separate() for comparing two fixed full pin tables.
    """
    full=compile_linear(values,parents,tuple(values),len(values))
    current=full.apply(draft)
    active={j:ps for j,ps in parents.items() if j not in draft}
    events=[]
    for role,proposals in (("P",alternatives),("U",futures)):
        for j,offers in _mapping(proposals).items():
            if j not in current:
                raise ValueError("unknown field")
            for x,cost in _mapping(offers).items():
                if x is None:
                    ps=parents.get(j,{})
                    y=values[j]+sum((_q(w)*(current[i]-values[i]) for i,w in ps.items()),F())
                    label="release"
                else:
                    ps,y,label={},_q(x),str(_q(x))
                events.append(replacement(f"{role}:{j}:{label}",j,private=role=="P",
                                          at_base=y,parents=ps,price=cost))
    return Catalogue(current,active,targets,events)
