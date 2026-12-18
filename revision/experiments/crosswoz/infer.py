"""One frozen 1.5B Request view. No evaluation labels are read."""
import os
os.environ["HF_HUB_OFFLINE"]="1"
os.environ["TRANSFORMERS_OFFLINE"]="1"
os.environ["HF_HUB_DISABLE_TELEMETRY"]="1"
os.environ["TOKENIZERS_PARALLELISM"]="false"
from task import HERE,candidates,check,samples,parse,render,system,digest,HASHES
import hashlib
import json
from pathlib import Path
import sys
import time
import platform

BATCH=64
CAP=32
SENTINEL="__USER_TEXT_SPLIT_XY__"


def initialise():
    import torch
    from transformers import AutoModelForCausalLM,AutoTokenizer
    sys.path.insert(0,str(HERE.parent/"phase3"))
    from fetch15 import snapshot
    m=snapshot("15")
    check(all(m.valid(m.ROOT/name,name) for name in m.FILE_IDS),"weight integrity")
    torch.manual_seed(0)
    torch.set_num_threads(2)
    flags=dict(local_files_only=True,trust_remote_code=False)
    tok=AutoTokenizer.from_pretrained(m.ROOT,padding_side="left",**flags)
    net=AutoModelForCausalLM.from_pretrained(m.ROOT,**flags,use_safetensors=True,
                                             dtype=torch.bfloat16,attn_implementation="sdpa").eval().to("cuda")
    return m,tok,net


class PrefixDecoder:
    def __init__(self,tok,net,vocab):
        import torch
        self.net=net
        self.tok=tok
        self.eos=net.generation_config.eos_token_id
        if type(self.eos)==int:
            self.eos=[self.eos]
        turns=[dict(role="system",content=system(vocab)),dict(role="user",content=SENTINEL)]
        self.head,self.tail=tok.apply_chat_template(turns,tokenize=False,
            add_generation_prompt=True).split(SENTINEL)
        ids=tok(self.head,return_tensors="pt",add_special_tokens=False).input_ids.to("cuda")
        self.prefix=ids.shape[1]
        cached=net(input_ids=ids,use_cache=True,logits_to_keep=1).past_key_values
        self.blocks=[(layer.keys,layer.values) for layer in cached.layers]
        self.stop_ids=torch.tensor(self.eos,device="cuda")

    def encode(self,row):
        return self.tok.encode(render(row)+self.tail,add_special_tokens=False)

    def batch(self,batch_ids):
        import torch
        from transformers.cache_utils import DynamicCache
        B=len(batch_ids)
        L=max(map(len,batch_ids))
        ids=torch.tensor([[self.tok.pad_token_id]*(L-len(b))+b for b in batch_ids],device="cuda")
        sizes=torch.tensor(list(map(len,batch_ids)),device="cuda")
        mask=torch.cat([torch.ones((B,self.prefix),device="cuda",dtype=torch.long),
                        (torch.arange(L,device="cuda").unsqueeze(0)>=L-sizes[:,None]).long()],1)
        positions=mask.cumsum(1)[:,-L:]-1
        # One read-only prefix is shared by all rows. Each dynamic cache
        # appends into fresh storage. No user content is kept across batches.
        kv=DynamicCache(((k.expand(B,-1,-1,-1),v.expand(B,-1,-1,-1)) for k,v in self.blocks),config=self.net.config)
        live=torch.ones(B,dtype=torch.bool,device="cuda")
        scores=[]
        generations=[]
        for _ in range(CAP):
            out=self.net(input_ids=ids,attention_mask=mask,position_ids=positions,
                         past_key_values=kv,use_cache=True,logits_to_keep=1)
            kv=out.past_key_values
            logits=out.logits[:,0,:].float()
            token=logits.argmax(dim=-1)
            logp=logits.log_softmax(-1).gather(1,token[:,None])[:,0]
            generations.append(token)
            scores.append(logp)
            live &= ~(token[:,None]==self.stop_ids[None,:]).any(1)
            if not live.any().item():
                break
            ids=token[:,None]
            mask=torch.cat([mask,mask.new_ones(B,1)],1)
            positions=positions[:,-1:]+1
        ids_all=torch.stack(generations,dim=1).tolist()
        lps=torch.stack(scores,dim=1).tolist()
        import math
        result=[]
        for ys,lp in zip(ids_all,lps):
            length=next((j for j,x in enumerate(ys) if x in self.eos),len(ys))
            raw=self.tok.decode(ys[:length],skip_special_tokens=False)
            conf=math.exp(sum(lp[:length])/length) if length else 0.0
            result.append(dict(raw=raw, confidence=conf, new_tokens=length))
        return result


def generate(split,records,outdir,decoder,vocab,metadata):
    dest=outdir/(split+".jsonl")
    check(not dest.exists() and not dest.with_suffix(".meta.json").exists(),"output exists")
    started=time.perf_counter()
    rows=[{"dialogue_id":r["dialogue_id"],"turn":r["turn"]} for r in records]
    tokens=[decoder.encode(r) for r in records]
    order=sorted(range(len(tokens)),key=lambda i:len(tokens[i]))
    import torch
    torch.cuda.reset_peak_memory_stats()
    for step in range(0,len(order),BATCH):
        pick=order[step:step+BATCH]
        results=decoder.batch([tokens[i] for i in pick])
        for i,pred in zip(pick,results,strict=True):
            rows[i].update(pred,slots=parse(pred["raw"],vocab))
        if step%(BATCH*8)==0:
            print(split,step+len(pick),len(rows),"seconds",round(time.perf_counter()-started),
                  "peak_MiB",round(torch.cuda.max_memory_allocated()/2**20),flush=True)
    with dest.open("x",encoding="utf8") as f:
        for row in rows:
            f.write(json.dumps(row,ensure_ascii=False)+"\n")
    meta=dict(metadata,split=split,n=len(rows),predictions_sha256=digest(dest),
              peak_bytes=torch.cuda.max_memory_allocated(),seconds_including_tokenisation=time.perf_counter()-started)
    dest.with_suffix(".meta.json").write_text(json.dumps(meta,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(split,"frozen",meta["predictions_sha256"],flush=True)


def run(outdir):
    import torch,transformers
    vocab=candidates()
    check(len(vocab)==55,"unexpected candidate count")
    m,tok,net=initialise()
    outdir.mkdir(exist_ok=True,parents=True)
    with torch.inference_mode():
        decoder=PrefixDecoder(tok,net,vocab)
        meta=dict(model=m.MODEL,revision=m.REV,weight_sha256=m.WEIGHT_SHA,
                  model_file_sha256={name:digest(m.ROOT/name) for name in m.FILE_IDS if name!="model.safetensors"},
                  corpus_hashes=HASHES,vocab=vocab,
                  sources={name:digest(HERE/name) for name in ("task.py","infer.py","../phase3/fetch15.py","../fetch_qwen.py")},
                  generation=dict(sample=False,batch=BATCH,max_new_tokens=CAP,dtype="bfloat16",attention="sdpa",
                                  eos=decoder.eos,prefix_tokens=decoder.prefix),
                  prefix_sha256=hashlib.sha256(decoder.head.encode()).hexdigest(),
                  suffix_sha256=hashlib.sha256(decoder.tail.encode()).hexdigest(),
                  python=platform.python_version(),torch=torch.__version__,transformers=transformers.__version__,
                  gpu=torch.cuda.get_device_name(0))
        demo=[dict(previous="",current="请问这家店几点开？"),dict(previous="需要我做什么？",current="就这样吧。")]
        checks=decoder.batch([decoder.encode(r) for r in demo])
        for row,response in zip(demo,checks):
            single=decoder.batch([decoder.encode(row)])[0]
            print("synthetic smoke: shared prefix vs single equal",response["raw"]==single["raw"],flush=True)
        for split in ("val","test"):
            generate(split,list(samples(split)),outdir,decoder,vocab,meta)


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--outdir",type=Path,default=HERE)
    run(parser.parse_args().outdir)
