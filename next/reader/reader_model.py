"""Pinned public extractive QA weights and tokenizer only. No account or remote code."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".cache"
MODEL = CACHE / "roberta-base-squad2"
REVISION = "adc3b06f79f797d1c575d5479d6f5efe54a9e3b4"
URL = f"https://huggingface.co/deepset/roberta-base-squad2/resolve/{REVISION}/"
# Git object IDs for small files, SHA256 for the LFS model, all from the public repository manifest.
MANIFEST = {
    "config.json": (571,"a1f66a8df792b74eb796ed468eb1fcb1d739d558"),
    "merges.txt": (456318,"226b0752cac7789c48f0cb3ec53eda48b7be36cc"),
    "special_tokens_map.json": (772,"e97d1993365bb21c88f390e8703e4c1af564821f"),
    "tokenizer_config.json": (79,"716c99719ef143bc426aac25d0c843c52a1bac8f"),
    "vocab.json": (898822,"0a39732b2d8be8e493cab3da68b68cc3e28221de"),
    "model.safetensors": (496254442,"ac5db66fdcfecb400345d09787b71009d60805ef9883451071669cf951b5e2c7"),
}


def check(filename, raw):
    size, digest = MANIFEST[filename]
    if len(raw) != size:
        raise ValueError(f"{filename} has an unexpected byte count")
    sha = hashlib.sha256(raw).hexdigest()
    actual = sha if len(digest)==64 else hashlib.sha1(f"blob {size}\0".encode() + raw).hexdigest()
    if actual != digest:
        raise ValueError(f"{filename} digest mismatch")
    return sha


def fetch(download=False):
    results = {}
    for filename,(size,_) in MANIFEST.items():
        dest = MODEL / filename
        if not dest.exists():
            if not download:
                raise FileNotFoundError(f"First run reader_model.py --download for {filename}")
            print("Fetching", filename, flush=True)
            request = Request(URL+filename, headers={"User-Agent":"dialogue-reader-verification/1.0"})
            with urlopen(request, timeout=120) as response:
                raw = response.read(size+1)
            check(filename,raw)
            MODEL.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
        results[filename] = check(filename, dest.read_bytes())
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--download",action="store_true")
    args = parser.parse_args()
    for key, sha in fetch(args.download).items():
        print(key,sha)
