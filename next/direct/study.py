"""From two independently scored boundaries to budgeted retrieval and exact regret."""
from pathlib import Path
from hashlib import sha256
from time import perf_counter
import json
import argparse
import sys

from repair import reconcile
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"minimax"))
from minimax import minimize,Endpoints
from packing import _pack,_individual,validated
from evaluate import ci_table
from retrieve import CACHE as PREV,BASE
import numpy as np

CACHE = HERE/".cache"
METHODS = ("exact","maximin","middle","marginal","product","D","I","F")


def product(start,end,sizes):
    p = np.zeros((len(start),3),dtype=float)
    for length in (1,2,3):
        offset = length-1
        p[offset:,offset] = start[:len(start)-offset].astype(float)*end[offset:]
        p[sizes<length,offset] = 0
    return np.floor(p*(10**9/max(1,float(p.max())))+.5).astype(np.int64)


def run():
    log = json.loads((CACHE/"models.json").read_text(encoding="utf8"))
    rows,dialog,coverage,loss,nodes = [],[],[],[],[]
    totals = np.zeros(3,dtype=np.int64)
    empty = pre_matched = 0
    start_time = perf_counter()
    for f in range(4):
        with np.load(PREV/f"validation_{f}.npz",allow_pickle=False) as z:
            grid,meta,base = [z[k] for k in ("grid","meta","base")]
        with np.load(PREV/f"decoded_all_{f}.npz",allow_pickle=False) as z:
            pooled = z["y"][:,4:6]
        ss,ee = [np.load(CACHE/f"{key}_{f}.npy",allow_pickle=False) for key in "se"]
        for key,v in zip("se",(ss,ee)):
            assert sha256(v.astype("<i8").tobytes()).hexdigest()==log[key]["hashes"][str(f)]
        a = 0
        for t,row in enumerate(meta):
            cap,n = map(int,row[6:8])
            g = grid[a:a+n]
            s,e = ss[a:a+n],ee[a:a+n]
            runs,c = g[:,0],g[:,1]
            gaps = np.r_[runs[1:]==1,True]
            left,right,pairs = reconcile(s,e,gaps)
            amount = sum(left)
            assert amount==sum(right)
            startmass,endmass = int(s.sum()),int(e.sum())
            totals += [startmass,endmass,amount]
            pre_matched += int(startmass==endmass==amount)
            coverage.append(2*amount/max(1,startmass+endmass))
            raw = int(base[t,list(BASE).index("F")])
            if not amount:
                empty += 1
                hit = [raw]*5
            else:
                law = Endpoints(left,right,gaps)
                table = np.zeros_like(law.base)
                for i,j,m in pairs:
                    table[j,j-i] += m
                assert np.array_equal(table,law.base)
                r = minimize(law,c,10,cap,max_nodes=20000)
                if not r.closed:
                    raise RuntimeError(f"open instance fold {f}, row {t}")
                loss.append(r.optimum/amount)
                nodes.append(r.nodes)
                _,cost,k,b = validated(law.base,c,10,cap)
                marginal,_ = _individual(law.item,cost,k,b)
                independent,_ = _pack(product(s,e,runs),cost,k,b)
                choices = r.selected,r.maximin,r.midpoint,marginal,independent
                assert all(x.sum()<=10 and c[x].sum()<=cap for x in choices)
                # Score only after all predictions are complete.
                hit = [int(g[:,2][x].sum()==row[3]) for x in choices]
            rows.append(hit+list(map(int,pooled[t]))+[raw])
            dialog.append(int(row[0]))
            a += n
        assert a==len(ss)==len(ee)==len(grid)
        print(f,len(rows),round(perf_counter()-start_time,2),"s",flush=True)
    y = np.asarray(rows)
    assert len(y)==3766 and y.sum(axis=0)[-3:].tolist()==[1817,1770,963]
    def dist(a):
        return dict(mean=round(float(np.mean(a)),9),
                    q_0_10_50_90_100=np.quantile(a,[0,.1,.5,.9,1]).round(9).tolist())
    dif = y[:,:1]-y[:,1:]
    ci = ci_table(dif,np.asarray(dialog))
    return dict(models=log,n=len(y),dialogs=len(set(dialog)),unrepaired_feasible=pre_matched,empty=empty,
        retained=dist(coverage),total_start=int(totals[0]),total_end=int(totals[1]),paired=int(totals[2]),
        regret=dist(loss),nodes=dist(nodes),closed=len(nodes),hits=dict(zip(METHODS,map(int,y.sum(axis=0)))),
        exact_against={m:dict(win=int((col>0).sum()),loss=int((col<0).sum()),
                      pp=round(100*float(col.mean()),6),ci_dialogue=ci[j]) for j,m in enumerate(METHODS[1:])
                      for col in (dif[:,j],)})


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    p = argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args = p.parse_args()
    path = HERE/"results.json"
    result = run()
    if args.write:
        path.write_bytes((json.dumps(result,indent=2)+"\n").encode())
    else:
        assert result==json.loads(path.read_text(encoding="utf8"))
    print("PASS",result["retained"],result["empty"],result["hits"],result["nodes"])
