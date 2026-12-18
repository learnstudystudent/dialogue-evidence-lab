"""Run the frozen Chinese extraction experiment. No label access."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import time
from collections import Counter

os.environ["HF_HUB_OFFLINE"]="1"
os.environ["TRANSFORMERS_OFFLINE"]="1"
os.environ["HF_HUB_DISABLE_TELEMETRY"]="1"
os.environ["TOKENIZERS_PARALLELISM"]="false"
from policy import parse, prompts, literal_baseline, dump

HERE=Path(__file__).resolve().parent
FILES=("run.py","policy.py","fetch15.py","../fetch_qwen.py")
BATCH=12
NEW=64


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def read(paths):
    return [json.loads(x) for x in paths.read_text("utf-8-sig").splitlines() if x.strip()]


def require(ok,why):
    if not ok:
        raise ValueError(why)


def valid_inputs(source):
    data=read(source)
    require(all(set(r)==set("id group names values parents target setup edit".split()) for r in data),
            "Unexpected fields. Use only unlabelled inputs.")
    require(len({r["id"] for r in data})==len(data)>0,"Missing rows or duplicate ids")
    for row in data:
        names=set(row["names"])
        require(len(names)==len(row["names"]) and names==set(row["values"])==set(row["parents"]),
                "Inconsistent field names")
        require(row["target"] in names and all(type(v) is int for v in row["values"].values()),
                "Invalid baseline")
    return data


def check(data,source,out):
    preds=read(out)
    meta=json.loads(out.with_suffix(".meta.json").read_text("utf8"))
    require(meta["code_sha256"]=={name:digest(HERE/name) for name in FILES},"Source drift")
    require(digest(source)==meta["input_sha256"] and digest(out)==meta["predictions_sha256"],"Hash drift")
    require(len(data)==len(preds)==meta["n"],"Number of rows")
    for p,r in zip(preds,data):
        require(p["id"]==r["id"],"Identifier mismatch")
        require(parse(p["raw"],r["names"],"json")==p["edits"],"JSON drift")
        require(parse(p["check_raw"],r["names"],"vector")==p["check_edits"],"Array drift")
        require(literal_baseline(r)==p["baseline"],"Baseline drift")
    print("PASS",out.name,meta["n"],meta["predictions_sha256"],flush=True)


def infer(data,args):
    import torch
    import transformers
    from transformers import AutoTokenizer,AutoModelForCausalLM,GenerationConfig
    from fetch15 import snapshot
    m=snapshot(args.size)
    require(all(m.valid(m.ROOT/name,name) for name in m.FILE_IDS),"Model files absent or changed")
    torch.manual_seed(0)
    torch.set_num_threads(2)
    flags=dict(trust_remote_code=False,local_files_only=True)
    tok=AutoTokenizer.from_pretrained(m.ROOT,padding_side="left",**flags)
    net=AutoModelForCausalLM.from_pretrained(m.ROOT,**flags,use_safetensors=True,
                                             dtype=torch.float32).eval().to(args.device)
    cfg=GenerationConfig(do_sample=False,num_beams=1,temperature=1.0,top_p=1.0,top_k=50,
                         eos_token_id=net.generation_config.eos_token_id,pad_token_id=tok.pad_token_id,
                         max_new_tokens=NEW,repetition_penalty=1.0)
    meta=dict(model=m.MODEL,revision=m.REV,weight_sha256=m.WEIGHT_SHA,
              sha256={name:digest(m.ROOT/name) for name in m.FILE_IDS},
              n=len(data),groups=len(Counter(r["group"] for r in data)),
              code_sha256={name:digest(HERE/name) for name in FILES},input_sha256=digest(args.inputs),
              generation=cfg.to_diff_dict(),dtype="float32",batch=BATCH,examples=4,
              python=platform.python_version(),torch=torch.__version__,transformers=transformers.__version__,
              device=args.device,gpu=torch.cuda.get_device_name(0) if args.device=="cuda" else None,
              prompt_sha256={},seconds={})
    records=[dict(id=r["id"],baseline=literal_baseline(r)) for r in data]
    with torch.inference_mode():
        for task,raw,key in [("json","raw","edits"),("vector","check_raw","check_edits")]:
            lines=[tok.apply_chat_template(prompts(r,task),tokenize=False,add_generation_prompt=True)
                   for r in data]
            meta["prompt_sha256"][task]=hashlib.sha256(dump(lines).encode("utf8")).hexdigest()
            start=time.perf_counter()
            for i in range(0,len(lines),BATCH):
                batch=tok(lines[i:i+BATCH],return_tensors="pt",padding=True,add_special_tokens=False).to(args.device)
                gen=net.generate(**batch,generation_config=cfg)
                texts=tok.batch_decode(gen[:,batch.input_ids.size(1):],skip_special_tokens=True)
                for j,t in enumerate(texts):
                    records[i+j][raw]=t
                    records[i+j][key]=parse(t,data[i+j]["names"],task)
                print(args.size, task, i+len(texts), len(lines),flush=True)
            meta["seconds"][task]=round(time.perf_counter()-start,3)
    with args.out.open("x",encoding="utf8") as f:
        f.writelines(dump(r)+"\n" for r in records)
    meta["predictions_sha256"]=digest(args.out)
    with args.out.with_suffix(".meta.json").open("x",encoding="utf-8") as f:
        f.write(json.dumps(meta,indent=2,ensure_ascii=False)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--inputs",type=Path,default=HERE/"inputs.jsonl")
    parser.add_argument("--out",type=Path)
    parser.add_argument("--size",choices=("05","15"),required=True)
    parser.add_argument("--device",choices=("cuda","cpu"),default="cuda")
    parser.add_argument("--verify-only",action="store_true")
    args=parser.parse_args()
    args.out=args.out or HERE/f"qwen{args.size}.jsonl"
    records=valid_inputs(args.inputs)
    if not args.verify_only:
        require(not args.out.exists() and not args.out.with_suffix(".meta.json").exists(),"Output exists")
        infer(records,args)
    check(records,args.inputs,args.out)
