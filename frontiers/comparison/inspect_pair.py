"""Local, standard-library CLI for assessing the effect of unknown grouping.

The two arrays are positions of the SAME relevant items in the same item
order. They are not top-k lists of IDs. Use null for absence at the selected
cutoff. With an optional degree histogram, all page degrees must be supplied
in item order. Never pass credentials or private text. No uploads are used.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from coupled import upper,upper_degrees,finish,advantage
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"evidence"))
from evidence_bounds import Margins


def positive(x):
    return type(x) is int and x>0


def inspect(spec):
    keys={"a","b","items","minimum","sizes","degrees","metric","cutoff"}
    if (not isinstance(spec,dict) or not {"a","b"}<=spec.keys()
            or spec.keys()-keys or any(not isinstance(spec[k],list) for k in ("a","b"))):
        raise ValueError("provide two arrays a,b and only documented options")
    n=len(spec["a"])
    if not n or len(spec["b"])!=n:
        raise ValueError("different or empty universes")
    cutoff=spec.get("cutoff",100)
    if not positive(cutoff):
        raise ValueError("positive integer cutoff required")
    items=spec.get("items",[f"item{i+1}" for i in range(n)])
    if (type(items) is not list or len(items)!=n or not all(type(t) is str and t for t in items)
            or len(set(items))!=n):
        raise ValueError("items must be unique nonempty names")
    def ranks(side):
        out=[]
        for v in spec[side]:
            if v is not None and not positive(v):
                raise ValueError("only a positive integer rank or null is allowed")
            out.append(min(v,cutoff+1) if v is not None else cutoff+1)
        return tuple(out)
    a,b=ranks("a"),ranks("b")
    metric=spec.get("metric","reciprocal")
    if metric not in ("reciprocal","complete"):
        raise ValueError("unknown metric")
    def utility(v):
        if v>cutoff:
            return Fraction()
        return Fraction(1,v) if metric=="reciprocal" else Fraction(1)
    s=spec.get("minimum",1)
    if not positive(s) or s>n:
        raise ValueError("impossible minimum size")
    if {"sizes","degrees"}&spec.keys():
        sz=spec.get("sizes")
        deg=spec.get("degrees")
        if (not isinstance(sz,list) or not sz or not isinstance(deg,list)
                or len(deg)!=n or any(not positive(x) or x>n for x in sz)
                or any(not positive(d) or d>len(sz) for d in deg)
                or sum(sz)!=sum(deg) or ("minimum" in spec and min(sz)!=s)):
            raise ValueError("check sizes and degrees")
        margins=Margins(tuple(sorted(sz)),tuple(deg))
        solve=lambda x,y:upper_degrees(x,y,margins,utility)
        info="sizes_and_degrees"
    else:
        solve=lambda x,y:upper(x,y,s,utility)
        info="minimum" if "minimum" in spec else "union_only"
    hi,gmax=solve(a,b)
    neg,gmin=solve(b,a)
    lo=-neg
    def describe(val,g):
        def depth(r):
            d=finish(g,r)
            return d if d<=cutoff else None
        if val!=advantage(g,a,b,utility):
            raise ArithmeticError("invalid witness")
        return dict(difference=str(val),value=round(float(val),9),
                    depth_a=depth(a),depth_b=depth(b),
                    groups=[[items[i] for i in sorted(row)] for row in g])
    return dict(metric=metric,cutoff=cutoff,information=info,
                conclusion=("A strictly higher" if lo>0 else "B strictly higher" if hi<0
                            else "equal" if hi==lo==0 else "strict ordering not guaranteed"),
                minimum=describe(lo,gmin),maximum=describe(hi,gmax))


DEMO={"items":["甲页","乙页"],"a":[2,1],"b":[42,5]}
if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("json_file",nargs="?",type=Path)
    a=cli.parse_args()
    try:
        d=json.loads(a.json_file.read_bytes()) if a.json_file else DEMO
        print(json.dumps(inspect(d),indent=2,ensure_ascii=False))
    except (OSError,ValueError) as err:
        cli.error(str(err))
