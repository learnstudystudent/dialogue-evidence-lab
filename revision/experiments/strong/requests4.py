"""Matched-prompt Qwen3 CrossWOZ view. Only user/system strings reach the model."""
import argparse
import hashlib
import platform
from pathlib import Path
import sys
import json
from .fetch import model

HERE=Path(__file__).resolve().parent
PEER=HERE.parent/"crosswoz"
sys.path.insert(0,str(PEER))
import infer as backend
from task import check,digest,samples,candidates,parse,HASHES

BATCH=12


def sources():
    return {str(p.relative_to(HERE.parent).as_posix()): digest(p) for p in
            (PEER/"task.py",PEER/"infer.py",HERE/"fetch.py",Path(__file__))}


def verify(dest):
    for split in ("val","test"):
        f=dest/(split+".jsonl")
        meta=json.loads(f.with_suffix(".meta.json").read_bytes())
        check(digest(f)==meta["predictions_sha256"] and meta["sources"]==sources(),"source drift")
        rows=[json.loads(line) for line in f.read_bytes().splitlines()]
        check(len(rows)==meta["n"]=={"val":4229,"test":4238}[split],"wrong count")
        for r in rows:
            check(parse(r["raw"],meta["vocab"])==r["slots"],"mismatch")
        print("PASS",f.name,len(rows),digest(f))


def run(dest):
    import torch,transformers
    m=model()
    check(all(m.valid(m.ROOT/n,n) for n in m.FILE_IDS),"model files")
    vocab=candidates()
    torch.manual_seed(0)
    torch.set_num_threads(2)
    opts=dict(local_files_only=True,trust_remote_code=False)
    tok=transformers.AutoTokenizer.from_pretrained(m.ROOT,padding_side="left",**opts)
    net=transformers.AutoModelForCausalLM.from_pretrained(m.ROOT,**opts,use_safetensors=True,
                         dtype=torch.bfloat16,attn_implementation="sdpa").eval().to("cuda")
    dest.mkdir(exist_ok=True,parents=True)
    backend.BATCH=BATCH
    with torch.inference_mode():
        decoder=backend.PrefixDecoder(tok,net,vocab)
        meta=dict(model=m.MODEL,revision=m.REV,files=m.FILE_IDS,corpus_hashes=HASHES,
            vocab=vocab,sources=sources(),generation=dict(sample=False,batch=BATCH,
            max_new_tokens=backend.CAP,dtype="bfloat16",attention="sdpa",
            eos=decoder.eos,prefix_tokens=decoder.prefix),
            prefix_sha256=hashlib.sha256(decoder.head.encode()).hexdigest(),
            suffix_sha256=hashlib.sha256(decoder.tail.encode()).hexdigest(),
            python=platform.python_version(),torch=torch.__version__,transformers=transformers.__version__,
            gpu=torch.cuda.get_device_name(0))
        # Check the concatenation at the prompt boundary and compare against
        # greedy decoding without prefix sharing on two artificial requests.
        from task import render
        demo=[dict(previous="",current="请问这家店几点开？"),dict(previous="需要我做什么？",current="就这样吧。")]
        observed=decoder.batch([decoder.encode(r) for r in demo])
        for r,o in zip(demo,observed):
            pre=tok.encode(decoder.head,add_special_tokens=False)
            text=decoder.head+render(r)+decoder.tail
            ids=tok.encode(text,add_special_tokens=False)
            check(ids==pre+decoder.encode(r),"prompt boundary")
            a=torch.tensor([ids],device="cuda")
            result=net.generate(input_ids=a,attention_mask=torch.ones_like(a),do_sample=False,
                max_new_tokens=backend.CAP,pad_token_id=tok.pad_token_id)
            txt=tok.decode(result[0,len(ids):],skip_special_tokens=True)
            check(txt==o["raw"],"cached decoding discrepancy")
        print("Two uncached smoke tests passed",flush=True)
        for split in ("val","test"):
            if not (dest/(split+".jsonl")).exists():
                backend.generate(split,list(samples(split)),dest,decoder,vocab,meta)
                torch.cuda.empty_cache()
    verify(dest)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--outdir",type=Path,default=HERE/"requests")
    ap.add_argument("--verify-only",action="store_true")
    a=ap.parse_args()
    (verify if a.verify_only else run)(a.outdir)
