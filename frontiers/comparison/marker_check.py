"""Truth-table verification without assuming the separating-family theorem."""
import argparse
from collections import Counter,defaultdict
from pathlib import Path
import json
from markers import Marker
from principal import Principal


def test(principal=False):
    stats=Counter()
    for n in range(1,5):
        size=1<<n
        u=size-1
        def fs(mask):
            return frozenset(j for j in range(n) if mask>>j&1)
        members=[fs(i) for i in range(size)]
        pred={k:defaultdict(set) for k in ("required","sufficient")}
        if principal:
            pred={"principal":defaultdict(set)}
        for selector in range(1,1<<u):
            union,intersection,solo=0,u,0
            groups=[]
            for g in range(1,size):
                if selector>>(g-1)&1:
                    union|=g
                    intersection&=g
                    if g.bit_count()==1:
                        solo|=g
                    groups.append(g)
            if union!=u:
                continue
            stats["families"]+=1
            f=[members[g] for g in groups]
            table=tuple(int(any((g&x)==g for g in groups)) for x in range(size))
            if principal:
                code=intersection if intersection in groups else 0
                pred["principal"][code].add(table)
                assert Principal.encode(f)==Principal(members[u],members[code])
                continue
            for k,m in [("required",intersection),("sufficient",solo)]:
                pred[k][m].add(table)
                assert Marker.encode(f,k)==Marker(members[u],members[m],k)
        for kind,patterns in pred.items():
            for m,tables in patterns.items():
                solver=(Principal(members[u],members[m]) if principal else Marker(members[u],members[m],kind))
                stats["classes"]+=1
                for i,x in enumerate(members):
                    v=[p[i] for p in tables]
                    assert solver.single(x)==(min(v),max(v))
                    stats["single"]+=1
                    for j,y in enumerate(members):
                        d={p[i]-p[j] for p in tables}
                        assert solver.paired(x,y)==(min(d),max(d))
                        f=solver.winning_family(x,y)
                        assert (f is not None)==(1 in d)
                        if f:
                            assert frozenset.union(*f)==members[u]
                            assert frozenset() not in f and any(g<=x for g in f) and not any(g<=y for g in f)
                            target=frozenset.intersection(*f) if kind=="required" else frozenset(
                                a for a in members[u] if frozenset((a,)) in f)
                            if principal:
                                target=Principal.encode(f).group
                            assert target==members[m]
                            stats["strict_witnesses"]+=1
                        stats["ordered_pairs"]+=1
    return dict(stats)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run without optimization")
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    p.add_argument("--principal",action="store_true")
    args=p.parse_args()
    d=test(args.principal)
    f=Path(__file__).with_name("principal_checks.json" if args.principal else "marker_checks.json")
    raw=(json.dumps(d,sort_keys=True,indent=2)+"\n").encode()
    if args.write:
        f.write_bytes(raw)
    assert raw==f.read_bytes()
    print("PASS",d)
