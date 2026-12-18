"""Verified public 1.5B files. No data other than the model repo goes on the wire."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from types import ModuleType
from importlib.util import spec_from_file_location, module_from_spec


def snapshot(size):
    root = Path(__file__).resolve().parents[1]
    spec = spec_from_file_location("snapshot", root / "fetch_qwen.py")
    m = module_from_spec(spec)
    spec.loader.exec_module(m)
    if size == "05":
        return m
    if size != "15":
        raise ValueError("size must be 05 or 15")
    m.MODEL = "Qwen/Qwen2.5-1.5B-Instruct"
    m.REV = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
    m.ROOT = root / "weights" / m.MODEL.split("/")[-1]
    m.WEIGHT_SHA = "dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee"
    m.FILE_IDS["model.safetensors"] = (3087467144, m.WEIGHT_SHA)
    m.FILE_IDS["config.json"] = (660, "f81ead14ab072d65a07817f83a3ee0e5a1890d10")
    return m


if __name__=="__main__":
    m=snapshot("15")
    m.ROOT.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(m.download,m.FILE_IDS))
    print("Validated",m.MODEL,m.REV)
