"""Independent consistency checks. Never sends text, invokes a model or scores a system."""
from collections import Counter
import json
from run import HERE, digest, valid_inputs, read, check, require
from policy import parse

FROZEN = {
    "policy.py": "d6bb68ea7a0a2c98fc82856ed5d253e9f68527f4ee87b229ea13584230f6b955",
    "run.py": "8e3fface762b1d403060223593136b18dc15ca25a12bd3c2c041af68ad0263ba",
    "create.py": "0d5128825dfb40e01d9fd40b95da964cb0cb515917b27eb07b31d38b16d9aef3",
    "inputs.jsonl": "87ed2b9d60330fa0ba293d6472119fbc2a3fdd99e62664aafec7ba042fd20c70",
    "gold.jsonl": "b004e7a9d09e7242c086568f93399970d980cbe3b74b7052b6e8ccf35acbc168",
}


def reference(data,gold):
    groups=Counter(r["group"] for r in data)
    stats=Counter()
    require(len(data)==len(gold)==120,"count")
    require(len(groups)==24 and set(groups.values())=={5},"group sizes")
    require(len({r["edit"] for r in data})==120,"duplicate wording")
    for r,g in zip(data,gold):
        require(r["id"]==g["id"] and r["group"]==g["group"],"identifiers")
        idx={name:i for i,name in enumerate(r["names"])}
        require(all(idx[p]<idx[c] for c,parents in r["parents"].items() for p in parents),"order")
        stats["rows"]+=1
        stats["multiple_parents_in_schema"]+=any(len(p)>1 for p in r["parents"].values())
        if g["edits"]=="?":
            require(g["answer"]=="?","ambiguous answer")
            stats["ambiguous"]+=1
            continue
        require(set(g["edits"]).issubset(idx),"field names")
        stats["empty_edits"]+=not g["edits"]
        stats["explicit_baseline"]+=any(v==r["values"][name] for name,v in g["edits"].items())
        stats["nonempty_edits_unchanged_target"]+=bool(g["edits"] and g["answer"]==r["values"][r["target"]])
        # Numeric presence is an integrity check only. It cannot certify semantic correctness.
        require(all(type(v) is int and str(v) in r["edit"] for v in g["edits"].values()),"literal")
        def effect(output):
            if output in g["edits"]:
                return g["edits"][output]-r["values"][output]
            return sum(coeff*effect(parent) for parent,coeff in r["parents"][output].items())
        require(effect(r["target"])+r["values"][r["target"]]==g["answer"],"answer")
    return dict(stats)


def parser_checks():
    keys=["X","Y"]
    require(parse("[0,null]",keys,"vector")=={"X":0},"zero vs null")
    require(parse("？",keys,"json")=="?","question")
    for text in ["[0]","null","[true,1]",'["1",2]',"[null,1.0]","Example [1,2]"]:
        require(parse(text,keys,"vector")=="INVALID","bad vector")
    for text in ['{"A":3}','{"X":3,"X":5}','{"X":null}','{"Y":"1"}','{"X":2} later']:
        require(parse(text,keys,"json")=="INVALID","bad JSON")


if __name__=="__main__":
    for name,sha in FROZEN.items():
        require(digest(HERE/name)==sha,"changed "+name)
    parser_checks()
    source=HERE/"inputs.jsonl"
    data=valid_inputs(source)
    print(json.dumps(reference(data,read(HERE/"gold.jsonl")),indent=2))
    for size in ("05","15"):
        check(data,source,HERE/("qwen"+size+".jsonl"))
