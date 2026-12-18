"""Blind prediction. No labels, no network. Run with Python 3.12 from project root."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import time

os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TRANSFORMERS_OFFLINE"] = "1"
os.environ["HF_HUB_DISABLE_TELEMETRY"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"

from fetch_qwen import FILE_IDS, MODEL, REV, ROOT, valid
from stimuli import CLASSES, bge_input, training_items, messages

HERE = Path(__file__).resolve().parent
CACHE = Path.home()/".cache"/"huggingface"/"hub"
BGE = {
    "bge_small": ("BAAI/bge-small-zh-v1.5", "7999e1d3359715c523056ef9478215996d62a620",
                  "7999e1d3359715c523056ef9478215996d62a620",
                  "354763b9b1357bc9c44f62c6be2276321081ed2567773608c0d0785b61d5a026"),
    "bge_large": ("BAAI/bge-large-zh-v1.5", "79e7739b6ab944e86d6171e44d24c997fc1e0116",
                  "0cc67d9f159c4037e86efde28c42dadf6e3de7aa",
                  "74541fa3bddf35c2ed35a7c21542776fb830cde7d372dbe05ca42aa70f2bf904"),
}


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(path):
    rows = [json.loads(s) for s in path.read_text(encoding="utf-8-sig").splitlines() if s.strip()]
    if not rows or any(set(row) != set("id anchor target x y new_x setup edit".split()) for row in rows):
        raise ValueError("Expected unlabeled input schema")
    if len({row["id"] for row in rows}) != len(rows):
        raise ValueError("Repeated id")
    return rows


def fit_model(args, rows, meta):
    import sklearn
    from sklearn.svm import LinearSVC
    from sklearn.feature_extraction.text import TfidfVectorizer

    dev = list(training_items())
    training = list(map(bge_input, dev))
    test = list(map(bge_input, rows))
    if set(training) & set(test):
        raise ValueError("Found overlap with our synthetic training utterances")
    meta.update(training_items=len(dev), sklearn=sklearn.__version__,
                exact_text_overlap=0, supervision="separate synthetic training utterances")
    if args.model == "char":
        vectorizer = TfidfVectorizer(analyzer="char", ngram_range=(1,3))
        train_x = vectorizer.fit_transform(training)
        test_x = vectorizer.transform(test)
        c = 1.0
    else:
        import torch
        from transformers import AutoConfig, AutoModel, AutoTokenizer
        name, cfg_rev, weight_rev, digest = BGE[args.model]
        folders = (args.weights or CACHE) / ("models--"+name.replace("/","--")) / "snapshots"
        config_dir, safe_dir = folders / cfg_rev, folders / weight_rev
        if sha256(safe_dir/"model.safetensors") != digest:
            raise ValueError("Unexpected BGE SHA-256")
        meta.update(model_name=name, config_revision=cfg_rev, weights_revision=weight_rev,
                    config_sha256=sha256(config_dir/"config.json"),
                    tokenizer_sha256=sha256(config_dir/"tokenizer.json"),
                    weights_sha256=digest, pooling="last_hidden_state [:,0,:] L2 normalised",
                    dtype="float32")
        flags = dict(local_files_only=True,trust_remote_code=False)
        tok = AutoTokenizer.from_pretrained(config_dir,**flags)
        cfg = AutoConfig.from_pretrained(config_dir,**flags)
        model=AutoModel.from_pretrained(safe_dir, config=cfg, **flags, use_safetensors=True,
                                        dtype=torch.float32).eval().to(args.device)
        def encode(sentences):
            output = []
            with torch.inference_mode():
                for i in range(0,len(sentences),args.batch):
                    item = tok(sentences[i:i+args.batch],padding=True,return_tensors="pt").to(args.device)
                    hidden = model(**item).last_hidden_state[:,0,:]
                    output.append(torch.nn.functional.normalize(hidden,dim=1).cpu())
            return torch.cat(output).numpy()
        train_x = encode(training)
        test_x = encode(test)
        c = 10.0
    clf = LinearSVC(C=c, dual=True, random_state=0, max_iter=10000).fit(train_x,[r["label"] for r in dev])
    raw = clf.decision_function(test_x)
    meta.update(classifier="LinearSVC", C=c, iterations=int(clf.n_iter_))
    return [dict(id=row["id"], pred=str(clf.classes_[s.argmax()]),
                 raw={str(label):float(score) for label,score in zip(clf.classes_,s)})
            for row, s in zip(rows,raw)]


def parse(raw, direct=False):
    clean = raw.strip()
    if clean in ("?", "？"):
        return "?"
    if direct:
        return int(clean) if re.fullmatch(r"[+-]?[0-9]+",clean) else "INVALID"
    return clean if clean in CLASSES else "INVALID"


def qwen(args, rows, meta):
    import torch
    from transformers import AutoTokenizer, AutoModelForCausalLM, GenerationConfig
    weights = args.weights or ROOT
    if any(not valid(weights/f, f) for f in FILE_IDS):
        raise ValueError("Qwen cache absent or changed. Run fetch_qwen.py.")
    flags = dict(local_files_only=True,trust_remote_code=False)
    tok = AutoTokenizer.from_pretrained(weights,padding_side="left",**flags)
    net = AutoModelForCausalLM.from_pretrained(weights, use_safetensors=True, **flags,
                                               dtype=torch.float32).eval().to(args.device)
    gen = GenerationConfig(do_sample=False, num_beams=1, repetition_penalty=1.0,
                           eos_token_id=net.generation_config.eos_token_id,
                           pad_token_id=tok.pad_token_id, max_new_tokens=16)
    tokens = [tok.encode(label,add_special_tokens=False) for label in CLASSES]
    if any(len(s)!=1 for s in tokens):
        raise ValueError("Labels must each be one token")
    meta.update(model_name=MODEL, revision=REV, sha256={f:sha256(weights/f) for f in FILE_IDS},
                dtype="float32", generation=gen.to_diff_dict(), prompt_examples=3,
                label_token_ids={c:t[0] for c,t in zip(CLASSES,tokens)})
    predictions = [dict(id=row["id"]) for row in rows]
    with torch.inference_mode():
        for direct in [False, True]:
            for i in range(0,len(rows),args.batch):
                prompts = [tok.apply_chat_template(messages(r,direct),tokenize=False,
                                                    add_generation_prompt=True)
                           for r in rows[i:i+args.batch]]
                batch = tok(prompts,padding=True,return_tensors="pt",add_special_tokens=False).to(args.device)
                result = net.generate(**batch,generation_config=gen,output_scores=not direct,
                                      return_dict_in_generate=True)
                texts = tok.batch_decode(result.sequences[:,batch.input_ids.size(1):],skip_special_tokens=True)
                if not direct:
                    scores = result.scores[0][:,[s[0] for s in tokens]].float().cpu().tolist()
                for j, raw in enumerate(texts):
                    if direct:
                        predictions[i+j].update(direct_raw=raw,direct=parse(raw,True))
                    else:
                        logits = dict(zip(CLASSES,scores[j]))
                        predictions[i+j].update(raw=raw,pred=parse(raw), label_logits=logits,
                                                pred_restricted=max(logits,key=logits.get))
    return predictions


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument("--inputs",type=Path,required=True)
    cli.add_argument("--out",type=Path,required=True)
    cli.add_argument("--model",choices=["bge_small","bge_large","char","qwen"],required=True)
    cli.add_argument("--device",choices=["cuda","cpu"],default="cuda")
    cli.add_argument("--weights",type=Path)
    cli.add_argument("--batch",type=int,default=8)
    args=cli.parse_args()
    if args.batch<1:
        cli.error("Batch size must be positive")
    if args.inputs.resolve()==args.out.resolve():
        cli.error("Input must differ from output")
    rows=read(args.inputs)
    meta=dict(python=platform.python_version(),input_sha256=sha256(args.inputs),
              n=len(rows), batch=args.batch, model=args.model,
              code_sha256={name:sha256(HERE/name) for name in
                           ("stimuli.py","predict.py","fetch_qwen.py")})
    if args.model!="char":
        import torch,transformers
        torch.manual_seed(0)
        torch.set_num_threads(2)
        meta.update(torch=torch.__version__,transformers=transformers.__version__,
                    device=args.device,gpu=torch.cuda.get_device_name(0) if args.device=="cuda" else None)
    start=time.perf_counter()
    output=qwen(args,rows,meta) if args.model=="qwen" else fit_model(args,rows,meta)
    meta["runtime_seconds_including_load"]=round(time.perf_counter()-start,3)
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text("".join(json.dumps(r,ensure_ascii=False)+"\n" for r in output),encoding="utf-8")
    meta["predictions_sha256"]=sha256(args.out)
    args.out.with_suffix(".meta.json").write_text(json.dumps(meta,ensure_ascii=False,indent=2)+"\n",
                                                 encoding="utf-8")
    print(args.model,len(output),meta["predictions_sha256"])


if __name__=="__main__":
    main()
