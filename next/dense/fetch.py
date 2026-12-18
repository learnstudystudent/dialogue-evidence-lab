"""Pinned public E5 weights and tokenizer only. No account or remote code."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
CACHE = HERE / ".cache"
MODEL = CACHE / "e5-small-v2"
REVISION = "ffb93f3bd4047442299a41ebb6fa998a38507c52"
URL = f"https://huggingface.co/intfloat/e5-small-v2/resolve/{REVISION}/"
# Git object IDs for small files, SHA256 for the LFS model, all from the public repository manifest.
MANIFEST = {
    "config.json": (615, "c5aba64a4d8f4c631ef0beddc89704232d2e649d"),
    "special_tokens_map.json": (125, "a8b3208c2884c4efb86e49300fdd3dc877220cdf"),
    "tokenizer.json": (711396, "688882a79f44442ddc1f60d70334a7ff5df0fb47"),
    "tokenizer_config.json": (314, "8046d4d4aff4529a10e0ad47043bdabd6304fb58"),
    "vocab.txt": (231508, "fb140275c155a9c7c5a3b3e0e77a9e839594a938"),
    "model.safetensors": (133466304, "45bfa60070649aae2244fbc9d508537779b93b6f353c17b0f95ceccb1c5116c1"),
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
                raise FileNotFoundError(f"First run fetch.py --download for {filename}")
            print("Fetching", filename, flush=True)
            request = Request(URL+filename, headers={"User-Agent":"md2d-public-e5-research/1.0"})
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
