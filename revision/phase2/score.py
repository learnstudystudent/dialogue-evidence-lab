"""Score frozen predictions only. Unparseable answers never count as correct."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from engine.linear import compile_linear, conditional_response
from engine.intent import propose

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"phase2"
PRED=ROOT/"experiments"
HASHES={
    "holdout_inputs":"9890142004e699a5ec19ba3894fe20de2204075e3be905b49beccb3fe2862e45",
    "holdout_gold":"59a296f673c46c9080ff1cf24b698081eccfde9d98e2ef1ac2aebefc07ba9bdf",
    "multi_inputs":"e8f9600292c6b2292ba3f2eee149982fc734495677f9a72f6bfe22334eaa8de2",
    "multi_gold":"be62fb34c20276ef1fec2fb09843b41468c772c9d7a110c64351a7a8a3705fe3"}


def read(folder,name):
    path=folder/(name+".jsonl")
    blob=path.read_bytes()
    if folder==DATA:
        digest=HASHES[name]
    else:
        meta=json.loads((folder/(name+".meta.json")).read_text("utf8"))
        digest=meta['predictions_sha256']
        if meta['input_sha256']!=HASHES['multi_inputs' if name=='multi' else 'holdout_inputs']:
            raise ValueError("unmatched inputs")
    if hashlib.sha256(blob).hexdigest()!=digest:
        raise ValueError("hash mismatch "+name)
    rows=[json.loads(x) for x in blob.splitlines()]
    out={r["id"]:r for r in rows}
    if len(out)!=48 or len(rows)!=len(out):
        raise ValueError("mismatched rows")
    return out


def summarize(gold,pred):
    hits={i:pred[i]==r["answer"] for i,r in gold.items()}
    groups=set(r["group"] for r in gold.values())
    return dict(correct=sum(hits.values()),n=len(hits),
                denominators=dict(Counter(str(r.get("mode",r.get("scenario"))) for r in gold.values())),
                invalid=sum(x=="INVALID" for x in pred.values()),
                all_in_group=sum(all(hits[i] for i in gold if gold[i]["group"]==g) for g in groups),
                groups=len(groups),
                by_case={str(c):sum(hits[i] for i in gold if gold[i].get("mode",gold[i].get("scenario"))==c)
                    for c in sorted(set(r.get("mode",r.get("scenario")) for r in gold.values()))})


def results(gold,preds,rows):
    r={}
    for name, answers in preds.items():
        r[name]=summarize(gold,answers)
        if name.endswith("engine"):
            wins=sum(answers[i]==y["answer"]!=preds["direct"][i] for i,y in gold.items())
            losses=sum(answers[i]!=y["answer"]==preds["direct"][i] for i,y in gold.items())
            r[name].update(corrected=wins,regressed=losses)
    for i,y in gold.items():
        rows.append(dict(id=i,group=y["group"],answer=y["answer"],
                         predictions={n:out[i] for n,out in preds.items()}))
    return r


def single(rows):
    inputs,gold=read(DATA,"holdout_inputs"),read(DATA,"holdout_gold")
    q=read(PRED,"qwen")
    preds={"direct":{i:p["direct"] for i,p in q.items()},
           "frozen_values":{i:x["y"] for i,x in inputs.items()}}
    for model in ("qwen","qwen_restricted","char","bge_small","bge_large","oracle"):
        p=q if model.startswith("qwen") else (gold if model=="oracle" else read(PRED,model))
        key="mode" if model=="oracle" else ("pred_restricted" if model=="qwen_restricted" else "pred")
        out={}
        for i,x in inputs.items():
            mode=p[i][key]
            answer="INVALID" if mode=="INVALID" else conditional_response(x["x"],x["y"],x["new_x"],mode)
            out[i]=int(answer) if not isinstance(answer,str) else answer
        preds[model+"_engine"]=out
    if any(x!=gold[i]["answer"] for i,x in preds["oracle_engine"].items()):
        raise AssertionError("single relation oracle mismatch")
    return results(gold,preds,rows)


def multi(rows):
    inputs,gold=read(DATA,"multi_inputs"),read(DATA,"multi_gold")
    q=read(PRED,"multi")
    preds={"direct":{i:p["direct"] for i,p in q.items()},
           "frozen_values":{i:r["values"][r["target"]] for i,r in inputs.items()},
           "qwen_engine":{}, "oracle_engine":{}, "direct_equations":{}}
    parsed=exact=coincide=0
    for i,x in inputs.items():
        y=gold[i]
        for idx, j in enumerate(x["names"]):
            if set(x["parents"][j])-set(x["names"][:idx]):
                raise ValueError("reference equation order is not topological")
        p=compile_linear(x['values'],x['parents'],[x['target']],len(x["names"]))
        def run(edits):
            value=p.apply(edits)[x["target"]]
            if value.denominator!=1:
                raise ValueError("non-integer answer on integer benchmark")
            return value.numerator
        if run(y["edits"])!=y["answer"]:
            raise AssertionError("multi-parent oracle mismatch")
        preds["oracle_engine"][i]=y["answer"]
        d=q[i]["edits"]
        proposed=propose(p.state(),q[i]["edits_raw"])
        if d=="INVALID":
            if proposed.status=="preview":
                raise AssertionError("invalid model output accepted")
            value=manual="INVALID"
        else:
            parsed+=1
            exact+=int(d==y["edits"])
            value=run(d)
            if not proposed.after or proposed.after.read()[x["target"]]!=value:
                raise AssertionError("preview mismatch")
            now={}
            for j in x["names"]:
                now[j]=d[j] if j in d else x["values"][j]+sum(
                    (now[a]-x["values"][a])*b for a,b in x["parents"][j].items())
            manual=now[x["target"]]
            if manual!=value:
                raise AssertionError("uncompressed baseline differs")
            coincide+=int(value==y["answer"] and d!=y["edits"])
        preds["qwen_engine"][i]=value
        preds["direct_equations"][i]=manual
    m=results(gold,preds,rows)
    m["edits"]=dict(valid_format=parsed,exact_dict=exact,right_output_wrong_edits=coincide)
    return m


def score(first_only=False):
    rows=[]
    metrics={"single":single(rows)}
    if not first_only:
        metrics["multi"]=multi(rows)
    return metrics,rows


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--first-only",action="store_true")
    cli.add_argument("--save",action="store_true")
    args=cli.parse_args()
    metrics,rows=score(args.first_only)
    if args.save and not args.first_only:
        (ROOT/"reports/model_scores.json").write_text(json.dumps(metrics,indent=2)+"\n",encoding="utf8")
        (ROOT/"reports/model_cases.jsonl").write_text("".join(json.dumps(x)+"\n" for x in rows),encoding="utf8")
    for group,results in metrics.items():
        for name,res in results.items():
            print(group,name,res)
