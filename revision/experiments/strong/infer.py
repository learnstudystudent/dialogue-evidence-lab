"""Secondary model and ablation after the first Mandarin experiment was scored.

Use only original inputs. No files with reference labels are read.
"""
import os
for k in ("HF_HUB_OFFLINE","TRANSFORMERS_OFFLINE","HF_HUB_DISABLE_TELEMETRY"):
    os.environ[k]="1"
os.environ["TOKENIZERS_PARALLELISM"]="false"

import argparse
import hashlib
import json
from pathlib import Path
import time
from experiments.phase3.policy import prompts,parse,dump
from experiments.phase3.fetch15 import snapshot
from .fetch import model

HERE=Path(__file__).resolve().parent
INPUT=HERE.parent/"phase3"/"inputs.jsonl"
SOURCE="87ed2b9d60330fa0ba293d6472119fbc2a3fdd99e62664aafec7ba042fd20c70"
RULES=("你在提取用户话中的直接写入指令。只给出已确认的变更表，不要补全原始数据，不计算联动。"
       "只返回 JSON 对象，键是指定字段，值是新整数。明确要求固定原值时可用字符串“原值”。"
       "例子、背景数字、已取消和未确定的提议都不写。后来的明确更正覆盖之前的。"
       "明确无需操作返回 {}。用户想改但无法确定具体哪一项或哪一个值则只返回 ?。")
EXAMPLES=[
    ("竹签/彩纸/丝带","竹签添到20根就行，彩纸请定死在35。丝带会按原先的设置自动变。",'{"竹签":20,"彩纸":35}'),
    ("山顶/谷底/水边","水边我刚说30米，不对，最后用26米。谷底22只是举例。",'{"水边":26}'),
    ("小组甲/小组乙","小组乙的名额是8个还是9个，我得问过同事才知道。","?"),
    ("前室/后室","把前室设成12的提议撤回，本轮不用改。","{}"),
    ("上衣/裙子/鞋","上衣数量保持原样，鞋要8双。",'{"上衣":"原值","鞋":8}'),
]


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def load_inputs():
    if digest(INPUT)!=SOURCE:
        raise ValueError("source changed")
    return list(map(json.loads,INPUT.read_bytes().splitlines()))


def prompt(row,mode):
    if mode!="compact":
        return prompts(row,mode)
    def usr(keys,edit):
        return dict(role="user",content=f"可写字段 {keys}\n本次指令 {edit}")
    out=[dict(role="system",content=RULES)]
    for keys,edit,answer in EXAMPLES:
        out.extend([usr(keys,edit),dict(role="assistant",content=answer)])
    out.append(usr("/".join(row["names"]),row["edit"]))
    return out


def decode(row,mode,s):
    if mode!="compact":
        return parse(s,row["names"],mode)
    def pairs(items):
        out=dict(items)
        if len(out)!=len(items):
            raise ValueError("duplicate")
        return out
    if s.strip() in ("?","？"):
        return "?"
    try:
        data=json.loads(s,object_pairs_hook=pairs)
        if type(data) is not dict or data.keys()-row["values"].keys():
            return "INVALID"
        obj={k: row["values"][k] if v=="原值" else v for k,v in data.items()}
        return parse(dump(obj),row["names"],"json")
    except (ValueError,KeyError,RecursionError):
        return "INVALID"


def prediction(net,tok,rows,mode,batch):
    import torch
    from transformers import GenerationConfig
    cfg=GenerationConfig(do_sample=False,num_beams=1,max_new_tokens=72,
                         pad_token_id=tok.pad_token_id,eos_token_id=net.generation_config.eos_token_id,
                         use_cache=True)
    text=[tok.apply_chat_template(prompt(row,mode),tokenize=False,add_generation_prompt=True)
          for row in rows]
    out=[]
    for i in range(0,len(rows),batch):
        seq=tok(text[i:i+batch],return_tensors="pt",padding=True,add_special_tokens=False).to(net.device)
        with torch.inference_mode():
            ids=net.generate(**seq,generation_config=cfg)
        decoded=tok.batch_decode(ids[:,seq.input_ids.shape[1]:],skip_special_tokens=True)
        for row,s in zip(rows[i:i+batch],decoded):
            out.append(dict(id=row["id"],raw=s,edits=decode(row,mode,s)))
        if len(out)%24==0 or len(out)==len(rows):
            print(mode,len(out),flush=True)
    return out


def inputs_sha():
    return {p.name:digest(p) for p in [Path(__file__),HERE/"fetch.py",HERE.parent/"phase3"/"policy.py"]}


def validate(dest,rows,mode):
    meta=json.loads(dest.with_suffix(".meta.json").read_bytes())
    raw=[json.loads(x) for x in dest.read_bytes().splitlines()]
    if (len(raw)!=len(rows) or meta["input"]!=SOURCE or meta["sha"]!=digest(dest) or
            meta["sources"]!=inputs_sha() or meta["mode"]!=mode):
        raise ValueError("artifacts changed")
    for x,d in zip(rows,raw):
        if x["id"]!=d["id"] or decode(x,mode,d["raw"])!=d["edits"]:
            raise ValueError("parse divergence")
    print("PASS",dest.name,len(rows),digest(dest),flush=True)
    return raw


def run(size,batch,outdir):
    import torch
    import transformers
    torch.manual_seed(308)
    torch.set_num_threads(2)
    start=time.monotonic()
    m=model() if size=="40" else snapshot(size)
    if not all(m.valid(m.ROOT/f,f) for f in m.FILE_IDS):
        raise ValueError("snapshot missing or changed")
    rows=load_inputs()
    opts=dict(local_files_only=True,trust_remote_code=False)
    tok=transformers.AutoTokenizer.from_pretrained(m.ROOT,padding_side="left",**opts)
    dtype=torch.bfloat16
    net=transformers.AutoModelForCausalLM.from_pretrained(m.ROOT,**opts,dtype=dtype,
        use_safetensors=True).eval().to("cuda")
    outdir.mkdir(exist_ok=True,parents=True)
    for mode in (["json","vector","compact"] if size=="40" else ["compact"]):
        dest=outdir/f"qwen{size}_{mode}.jsonl"
        if dest.exists():
            validate(dest,rows,mode)
            continue
        raw=prediction(net,tok,rows,mode,batch)
        dest.write_bytes(("".join(dump(r)+"\n" for r in raw)).encode())
        meta=dict(mode=mode,size=size,input=SOURCE,sha=digest(dest),sources=inputs_sha(),
            model=m.MODEL,revision=m.REV,n=len(raw),batch=batch,dtype=str(dtype),
            torch=torch.__version__,transformers=transformers.__version__,seconds_cumulative=round(time.monotonic()-start,2),
            peak_bytes=torch.cuda.max_memory_allocated(),gpu=torch.cuda.get_device_name())
        dest.with_suffix(".meta.json").write_bytes((json.dumps(meta,indent=2)+"\n").encode())
        validate(dest,rows,mode)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--size",choices=("05","15","40"),default="40")
    ap.add_argument("--batch",type=int,default=4)
    ap.add_argument("--outdir",type=Path,default=HERE)
    ap.add_argument("--verify-only",action="store_true")
    args=ap.parse_args()
    if args.verify_only:
        for size,mode in (("05","compact"),("15","compact"),("40","json"),("40","vector"),("40","compact")):
            validate(args.outdir/f"qwen{size}_{mode}.jsonl",load_inputs(),mode)
    else:
        run(args.size,args.batch,args.outdir)
