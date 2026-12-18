"""Optional input-free download into a private model cache inside experiments."""
from hashlib import file_digest, sha256
import json
from pathlib import Path
from urllib.request import urlopen

BASE=Path(__file__).resolve().parent


def acquire():
    index=json.loads((BASE / "bge_files.json").read_text("utf-8"))
    for model in index.values():
        repo=model["repo"]
        for rev, entries in model["snapshots"].items():
            path=BASE/"weights"/"hub"/("models--"+repo.replace("/","--"))/"snapshots"/rev
            path.mkdir(exist_ok=True,parents=True)
            for name, sha in entries.items():
                dest=path/name
                if dest.exists():
                    with dest.open("rb") as stream:
                        if file_digest(stream,"sha256").hexdigest() != sha:
                            raise ValueError(f"Unexpected file: {dest}")
                    continue
                part=dest.with_name(name+".part")
                url=f"https://huggingface.co/{repo}/resolve/{rev}/{name}?download=true"
                hasher=sha256()
                with urlopen(url,timeout=90) as source, part.open("wb") as out:
                    while chunk:=source.read(1024*1024):
                        hasher.update(chunk)
                        out.write(chunk)
                if hasher.hexdigest()!=sha:
                    raise ValueError(f"Unexpected SHA-256: {dest}")
                part.rename(dest)
                print(repo,name,"verified",flush=True)


if __name__=="__main__":
    acquire()
