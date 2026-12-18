"""Recompute OOF margins or the two confidence models, allowing no writes."""
from . import fit, oof
from .plan import OUT, sha256
import argparse

PINS = {
    "train_oof.npz":"de86d35eae7d261b91c67ae451fe413a4f7c3f287afe8bf39773b0022d11b860",
    "oof_meta.json":"21869a14103769f978747b406317737311fa4f5980bcaeee5abb284381acc8a9",
}


def compare(path, data):
    value = sha256(data).hexdigest()
    if data != path.read_bytes() or (path.name in PINS and value != PINS[path.name]):
        raise RuntimeError("replay differs "+path.name)
    print("BYTE MATCH",path.name,flush=True)
    return value


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--stage", choices=("all", "oof", "models"), default="all")
    arg = p.parse_args()
    if arg.stage in ("oof","all"):
        oof.run(OUT, save=compare)
    if arg.stage in ("models","all"):
        fit.run(OUT, save=compare)
    print("PASS read-only replay",arg.stage,flush=True)
