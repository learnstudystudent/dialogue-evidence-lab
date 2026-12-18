"""Optional verified public download. No hub login or custom model code."""
import hashlib
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import requests

MODEL = "Qwen/Qwen2.5-0.5B-Instruct"
REV = "7ae557604adf67be50417f59c2c2f167def9a775"
ROOT = Path(__file__).resolve().parent / "weights" / MODEL.split("/")[-1]
WEIGHT_SHA = "fdf756fa7fcbe7404d5c60e26bff1a0c8b8aa1f72ced49e7dd0210fe288fb7fe"
FILE_IDS = {
    "model.safetensors": (988097824, WEIGHT_SHA),
    "config.json": (659, "0dbb161213629a23f0fc00ef286e6b1e366d180f"),
    "generation_config.json": (242, "dfc11073787daf1b0f9c0f1499487ab5f4c93738"),
    "tokenizer_config.json": (7305, "07bfe0640cb5a0037f9322287fbfc682806cf672"),
    "merges.txt": (1671839, "20024bfe7c83998e9aeaf98a0cd6a2ce6306c2f0"),
    "tokenizer.json": (7031645, "443909a61d429dff23010e5bddd28ff530edda00"),
    "vocab.json": (2776833, "4783fe10ac3adce15ac8f358ef5462739852c569"),
    "LICENSE": (11343, "6634c8cc3133b3848ec74b9f275acaaa1ea618ab"),
}


def valid(path, name):
    size, expected = FILE_IDS[name]
    if not path.is_file() or path.stat().st_size != size:
        return False
    if name.endswith(".safetensors"):
        with path.open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest() == expected
    return hashlib.sha1(f"blob {size}\0".encode() + path.read_bytes()).hexdigest() == expected


def download(name):
    dest = ROOT / name
    if valid(dest, name):
        return
    if dest.exists():
        raise ValueError(f"Unexpected existing file: {dest}")
    part = dest.with_suffix(dest.suffix + ".part")
    url = f"https://huggingface.co/{MODEL}/resolve/{REV}/{name}"
    for trial in range(6):
        if valid(part, name):
            part.rename(dest)
            return
        start = part.stat().st_size if part.exists() and part.stat().st_size < FILE_IDS[name][0] else 0
        try:
            with requests.get(url, params={"download": "true", "retry": str(trial)},
                              headers={"Range": f"bytes={start}-"} if start else {},
                              stream=True, timeout=(15, 60), auth=lambda r:r) as res:
                if res.status_code not in (200,206):
                    print(name,"HTTP",res.status_code,flush=True)
                else:
                    append = res.status_code == 206
                    if append and not res.headers.get("Content-Range","").startswith(f"bytes {start}-"):
                        raise ValueError("Unexpected content range")
                    with part.open("ab" if append else "wb") as stream:
                        for block in res.iter_content(1024*1024):
                            stream.write(block)
                            if stream.tell() % (128*1024*1024)==0:
                                print(name, stream.tell(),flush=True)
                    if valid(part, name):
                        part.rename(dest)
                        print(name,"verified",flush=True)
                        return
        except requests.RequestException as err:
            print(name,type(err).__name__,flush=True)
        time.sleep(trial+1)
    raise ValueError(f"Cannot obtain verified file: {name}")


if __name__ == "__main__":
    ROOT.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(download,FILE_IDS))
    print("Validated",MODEL,REV)
