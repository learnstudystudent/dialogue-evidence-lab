"""Predefined paired test. No labels or execution-engine calls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re

os.environ["HF_HUB_OFFLINE"]="1"
os.environ["TRANSFORMERS_OFFLINE"]="1"
os.environ["HF_HUB_DISABLE_TELEMETRY"]="1"
os.environ["TOKENIZERS_PARALLELISM"]="false"
from fetch_qwen import FILE_IDS, MODEL, REV, ROOT, valid

HERE=Path(__file__).resolve().parent
BATCH=8
NEW=80
RULES="""你处理一轮数值修改，用户明确指定的绝对值优先，包括明确重申保持原值。
没有被明确指定的根字段不变。其他未指定字段的新值是它的初值加上各父字段的变化量乘相应系数的和。
依赖的格式为“子字段: {父字段: 系数}”。用户没有明确指定的间接变化不属于用户指定项。
严格按格式输出，禁止解释或使用代码块。"""
TASK={
    "direct":"只输出更新后目标字段的一个十进制整数。",
    "edits":'只输出本轮用户明确指定的字段和对应绝对新值，格式为一个 JSON 对象，字段名必须完全一致。不要列出间接变化或未提到的字段。'
}
DEMOS=[
    ({"setup":"用进件和退件的变动更新净件数。","names":["进件","退件","净件数"],
      "values":{"进件":45,"退件":3,"净件数":42},
      "parents":{"净件数":{"进件":1,"退件":-1}},
      "edit":"把进件改成51。","target":"净件数"},
     {"direct":"48","edits":'{"进件":51}'}),
    ({"setup":"甲影响乙，乙和丙的变化共同影响丁。","names":["甲","乙","丙","丁"],
      "values":{"甲":2,"乙":4,"丙":7,"丁":11},
      "parents":{"乙":{"甲":2},"丁":{"乙":1,"丙":1}},
      "edit":"甲改为6，乙仍然固定为4，丙调到8。","target":"丁"},
     {"direct":"12","edits":'{"甲":6,"乙":4,"丙":8}'}),
]


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def render(row):
    def dump(data):
        return json.dumps(data,ensure_ascii=False,separators=(",",":"))
    return "\n".join([f"任务：{row['setup']}",f"已知字段：{dump(row['names'])}",
                      f"初值：{dump(row['values'])}", f"依赖：{dump(row['parents'])}",
                      f"目标：{row['target']}",f"用户本轮修改：{row['edit']}"])


def messages(row, task):
    result=[dict(role="system",content=RULES+"\n"+TASK[task])]
    for prompt, answers in DEMOS:
        result.extend([dict(role="user",content=render(prompt)),
                       dict(role="assistant",content=answers[task])])
    result.append(dict(role="user",content=render(row)))
    return result


def direct(raw):
    text=raw.strip()
    return int(text) if re.fullmatch(r"-?(?:0|[1-9][0-9]*)",text) else "INVALID"


def edits(raw, names):
    def unique(pairs):
        obj=dict(pairs)
        if len(obj)!=len(pairs):
            raise ValueError("duplicate key")
        return obj
    try:
        obj=json.loads(raw,object_pairs_hook=unique)
    except (ValueError,RecursionError):
        return "INVALID"
    if type(obj) is not dict or not set(obj).issubset(names) or any(type(v) is not int for v in obj.values()):
        return "INVALID"
    return obj


def read(path):
    data=[json.loads(line) for line in path.read_text("utf-8-sig").splitlines() if line.strip()]
    if not data or len({row["id"] for row in data})!=len(data):
        raise ValueError("missing rows or duplicate ids")
    for row in data:
        if set(row)!=set("id setup edit names values parents target".split()):
            raise ValueError("expected unlabelled data only")
        names=set(row["names"])
        if len(names)!=len(row["names"]) or row["target"] not in names or set(row["values"])!=names:
            raise ValueError("invalid field schema")
        if set(row["parents"])-names or any(type(v) is not int for v in row["values"].values()):
            raise ValueError("invalid field names or initial values")
        for parent in row["parents"].values():
            if set(parent)-names or any(type(k) is not int or k==0 for k in parent.values()):
                raise ValueError("invalid dependence")
    return data


def verify(src, out):
    rows=read(src)
    preds=[json.loads(l) for l in out.read_text("utf-8").splitlines()]
    meta=json.loads(out.with_suffix(".meta.json").read_text("utf-8"))
    if (sha(src)!=meta["input_sha256"] or sha(out)!=meta["predictions_sha256"]
        or any(sha(HERE/n)!=digest for n,digest in meta["code_sha256"].items())
        or len(rows)!=len(preds) or len(rows)!=meta["n"]):
        raise ValueError("mismatched contents")
    for r,p in zip(rows,preds):
        if (p["id"]!=r["id"] or p["direct"]!=direct(p["direct_raw"])
            or p["edits"]!=edits(p["edits_raw"],r["names"])):
            raise ValueError("inconsistent output")
    print("PASS",len(rows),"aligned predictions and strict parses")


def run(args):
    rows=read(args.inputs)
    if args.out.exists() or args.out.with_suffix(".meta.json").exists():
        raise FileExistsError("A previous run exists. Use a fresh output path.")
    if any(not valid(ROOT/n,n) for n in FILE_IDS):
        raise ValueError("Qwen files missing or changed")
    import torch
    import transformers
    from transformers import AutoModelForCausalLM,AutoTokenizer,GenerationConfig
    torch.manual_seed(0)
    torch.set_num_threads(2)
    flags=dict(local_files_only=True,trust_remote_code=False)
    tok=AutoTokenizer.from_pretrained(ROOT,padding_side="left",**flags)
    net=AutoModelForCausalLM.from_pretrained(ROOT,use_safetensors=True,dtype=torch.float32,
                                             **flags).eval().to(args.device)
    config=GenerationConfig(do_sample=False,num_beams=1,repetition_penalty=1.0,
                            temperature=1.0,top_k=50,top_p=1.0,
                            eos_token_id=net.generation_config.eos_token_id,
                            pad_token_id=tok.pad_token_id,max_new_tokens=NEW)
    meta=dict(python=platform.python_version(),torch=torch.__version__,transformers=transformers.__version__,
              device=args.device,gpu=torch.cuda.get_device_name(0) if args.device=="cuda" else None,
              batch=BATCH,dtype="float32", model=MODEL,revision=REV,
              weight_sha256=sha(ROOT/"model.safetensors"),generation=config.to_diff_dict(),
              n=len(rows),examples=len(DEMOS),input_sha256=sha(args.inputs),
              code_sha256={n:sha(HERE/n) for n in ("multi.py","fetch_qwen.py")})
    out=[{"id":r["id"]} for r in rows]
    with torch.inference_mode():
        for task in ("direct","edits"):
            for i in range(0,len(rows),BATCH):
                prompts=[tok.apply_chat_template(messages(r,task),tokenize=False,add_generation_prompt=True)
                         for r in rows[i:i+BATCH]]
                batch=tok(prompts,return_tensors="pt",padding=True,add_special_tokens=False).to(args.device)
                result=net.generate(**batch,generation_config=config)
                decoded=tok.batch_decode(result[:,batch.input_ids.size(1):],skip_special_tokens=True)
                for j,text in enumerate(decoded):
                    out[i+j][task+"_raw"]=text
                    out[i+j][task]=direct(text) if task=="direct" else edits(text, rows[i+j]["names"])
    with args.out.open("x",encoding="utf8") as f:
        for row in out:
            f.write(json.dumps(row,ensure_ascii=False)+"\n")
    meta["predictions_sha256"]=sha(args.out)
    args.out.with_suffix(".meta.json").write_text(json.dumps(meta,ensure_ascii=False,indent=2)+"\n",
                                                 encoding="utf8")
    verify(args.inputs,args.out)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--inputs",type=Path,default=HERE.parent/"phase2"/"multi_inputs.jsonl")
    parser.add_argument("--out",type=Path,default=HERE/"multi.jsonl")
    parser.add_argument("--device",choices=["cuda","cpu"],default="cuda")
    parser.add_argument("--verify-only",action="store_true")
    args=parser.parse_args()
    if args.verify_only:
        verify(args.inputs,args.out)
    else:
        run(args)
