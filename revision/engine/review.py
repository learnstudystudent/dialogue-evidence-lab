"""Pure validation and clarification for integer binding proposals. No side effects."""
from .marked import dialogue_catalogue,_encode
from .compressed import compressed_confirmations
from .access import PartialAccess,bounded_confirmations
from .confirm import minimum_confirmations
from .linear import _mapping, _name, _list,compile_linear


def _table(raw,names,allow_none):
    allowed=set(names)
    data={}
    for field,x in _mapping(raw).items():
        if _name(field) not in allowed:
            raise ValueError("未知字段 "+field)
        if type(x) is not int and not (allow_none and x is None):
            raise ValueError("字段需填整数，明确解除固定可填 null")
        data[field]=x
    return data


def _offers(raw,names):
    out={}
    for field,items in _mapping(raw).items():
        if _name(field) not in names or not isinstance(items,(tuple,list)):
            raise ValueError("备选值需按已知字段分组并使用列表")
        if any(v is not None and type(v) is not int for v in items) or len(set(items))!=len(items):
            raise ValueError("取值需为互异整数或 null")
        out[field]=tuple(items)
    return out


def _question(field,x):
    if x is None:
        return f"「{field}」是否继续按原规则计算？如要单独固定，请给出数值。"
    return f"「{field}」是否明确固定为 {x}？也可以给出其他数值，或改成按原规则计算。"


def audit(spec,answers=None):
    """Find exact minimum confirmations if tractable, otherwise return a bracket.

    No automatic natural-language extraction is used. The selected answers
    replace nominal pins before the remaining questions are recomputed.
    """
    must={"values","parents","draft","alternatives","targets","future","budget","scope"}
    if not must<=_mapping(spec).keys() or set(spec)-must-{"costs"}:
        raise ValueError("请求的字段缺失或包含不支持的约束")
    names=tuple(_mapping(spec["values"]))
    base=_table(spec["values"],names,False)
    parents={j:_table(col,names,False) for j,col in _mapping(spec["parents"]).items()}
    targets=_list(spec["targets"])
    plan=compile_linear(base,parents,targets,len(names))
    draft=_table(spec["draft"],names,False)
    choices=_offers(spec["alternatives"],names)
    future=_offers(spec["future"],names)
    k=spec["budget"]
    if k is not None and (type(k) is not int or k<0):
        raise ValueError("budget 只接受非负整数或 null")
    scope=spec["scope"]
    if scope not in ("outputs","bindings"):
        raise ValueError("scope 可取 outputs 或 bindings")
    answered=_table({} if answers is None else answers,names,True)
    if answered.keys()-choices.keys():
        raise ValueError("仅接受有备选解释的字段作为核对反馈")
    for i,x in answered.items():
        if x is None:
            draft.pop(i,None)
        else:
            draft[i]=x
    prices=_table(spec.get("costs",{}),choices,False)
    if any(v<0 for v in prices.values()):
        raise ValueError("核对成本必须非负")
    alt={i:{v:1 for v in vs if v!=draft.get(i)}
         for i,vs in choices.items() if i not in answered}
    alt={i:d for i,d in alt.items() if d}
    costs={i:prices.get(i,1) for i in alt}
    cat=dialogue_catalogue(base,parents,draft,targets,alt,
                           {i:dict.fromkeys(vs,0) for i,vs in future.items()})
    w=cat.cheapest(max_shared=k)
    if scope=="bindings":
        # Every independently variable key must be checked for exact provenance.
        keys=tuple(sorted(alt))
        certificate=dict(fields=list(keys),cost=sum(costs.values()),type="all_bindings",exact=True)
    elif k is None:
        cut=minimum_confirmations(cat,costs=costs)
        keys=cut.fields
        certificate=dict(**cut.as_dict(),type="unlimited",exact=True)
    else:
        try:
            cut=compressed_confirmations(cat,k,costs=costs)
            keys=cut.fields
            certificate=dict(**cut.as_dict(),type="compressed",exact=True)
        except PartialAccess:
            cut=bounded_confirmations(cat,k,costs=costs)
            keys=cut.fields
            certificate=dict(**cut.as_dict(),type="bounded")
    effective={i:_encode(v) for i,v in plan.apply(draft).items()}
    return dict(status="review" if keys else "scope_agreement",
        scope=scope,budget=k,targets=list(targets),draft=draft,answers=answered,
        outputs=effective,unresolved=sorted(alt),ask=list(keys),
        questions=[dict(field=j,prompt=_question(j,draft.get(j)),suggested=draft.get(j),
                     other_options=list(alt[j])) for j in keys],
        plan=certificate,counterexample=w.as_dict() if w is not None else None,
        assumptions=["仅对列明的可独立组合备选和后续指令成立。","确认当前草案才适用原证明，收到更正须重算。",
          "仅预览，不自动修改任何外部数据。"])
