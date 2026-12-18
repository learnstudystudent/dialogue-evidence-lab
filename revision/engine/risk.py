"""Calibration of observable errors in an affine dialogue state.

Only calibration reads truth. At inference a callback is used exclusively for
fields selected for review. No exchangeability guarantee is inferred from data.
"""
from dataclasses import dataclass
from math import inf, isfinite
from .linear import _mapping, _name, _list
from .marked import Catalogue, Example, dialogue_catalogue
from .review import audit,_table,_offers


@dataclass(frozen=True)
class Risk:
    score:float
    example:Example|None


def _confidence(m):
    s={_name(j):w for j,w in _mapping(m).items()}
    if any(type(v) not in (float,int) or not isfinite(v) for v in s.values()):
        raise ValueError("one finite confidence score per possible error site required")
    return s


def bottleneck(cat,confidence,k=None):
    """Largest minimum private confidence of any executable bad subcollection.

    Private choices are the model's errors relative to the labelled system.
    A widest path uses a boolean flag and, when bounded, a shared-action count.
    A second pass returns an executable example despite possible cancellations.
    """
    if not isinstance(cat,Catalogue) or (k is not None and (type(k) is not int or k<0)):
        raise ValueError("expected a catalogue and nonnegative budget or None")
    s=_confidence(confidence)
    if {a.site for a in cat.actions if a.private}!=s.keys():
        raise ValueError("confidence keys must equal the private sites")
    best=-inf
    table={}
    for j in cat._order:
        row={}
        for a in cat._bysite[j]:
            def add(marked,used,value):
                after=used+int(not a.private)
                if k is not None and after>k:
                    return
                idx=(marked or a.private,0 if k is None else after)
                value=min(value,s[j]) if a.private else value
                row[idx]=max(row.get(idx,-inf),value)
            if a.at_base!=cat._base[j]:
                add(False,0,inf)
            for i,w in cat._arcs[a.key]:
                for (flag,h),v in table[i].items():
                    add(flag,h,v)
        table[j]=row
        if cat._readout[j]:
            best=max([best]+[v for (marked,h),v in row.items() if marked])
    if best==-inf:
        return Risk(best,None)
    keys=[a.key for a in cat.actions if not a.private or s[a.site]>=best]
    w=cat.cheapest(available=keys,max_shared=k)
    if w is None or min(s[cat._table[key].site] for key in w.private)!=best:
        raise ArithmeticError("failed to reconstruct a tight hazard")
    return Risk(best,w)


def _inputs(values,parents,targets,draft,future,confidence):
    base=_table(values,_mapping(values),False)
    edges={_name(j):_table(row,base,False) for j,row in _mapping(parents).items()}
    ts=_list(targets)
    d=_table(draft,base,False)
    u=_offers(future,base)
    s=_confidence(confidence)
    if s.keys()-base.keys():
        raise ValueError("unknown confidence key")
    return base,edges,ts,d,u,s


def calibration_risk(values,parents,targets,draft,truth,future,confidence,k=None):
    """For a labelled dialogue, test every subset of wrong nominal bindings."""
    b,a,t,d,u,s=_inputs(values,parents,targets,draft,future,confidence)
    y=_table(truth,b,False)
    err={i for i in b if y.get(i)!=d.get(i)}
    if err-s.keys():
        raise ValueError("truth differs at a fixed field")
    cat=dialogue_catalogue(b,a,y,t,{i:{d.get(i):1} for i in sorted(err)},
                                 {i:dict.fromkeys(vs,0) for i,vs in u.items()})
    return bottleneck(cat,{i:s[i] for i in err},k)


def resolve(values,parents,targets,draft,future,confidence,q,reply,*,k=None,costs=None):
    """Resolve low-confidence positions over all integer pins and releases.

    The low-score alphabet {None,0,1} suffices to certify every integer-valued
    alternative, by affinity in the absolute pin values for fixed pin masks.
    Each user response must be an integer or None. Only the resulting view is
    certified, conditionally on the calibrated good event and truthful feedback.
    """
    b,a,t,d,u,s=_inputs(values,parents,targets,draft,future,confidence)
    if type(q) not in (float,int) or q!=q or not callable(reply):
        raise ValueError("expected a threshold and a reply callback")
    low=sorted(i for i,v in s.items() if v<=q)
    c=_table({} if costs is None else costs,s,False)
    if any(v<0 for v in c.values()):
        raise ValueError("negative price")
    spec=dict(values=b,parents=a,targets=t,draft=d,future=u,budget=k,scope="outputs",
              alternatives={j:[None,0,1] for j in low},costs={j:c.get(j,1) for j in low})
    answers={}
    rounds=[]
    while True:
        state=audit(spec,answers)
        if not state["ask"]:
            return dict(checked=answers,rounds=rounds,low=low,outputs=state["outputs"],
                        draft=state["draft"],cost=sum(spec["costs"][i] for i in answers))
        rounds.append(dict(fields=state["ask"],cost=state["plan"]["cost"],exact=state["plan"]["exact"]))
        for j in state["ask"]:
            if j in answers:
                raise ArithmeticError("repeated query")
            value=reply(j)
            if value is not None and type(value) is not int:
                raise ValueError("expected an integer or None for a release")
            answers[j]=value
