"""Download the pinned public Qwen3-4B-Instruct-2507 snapshot, hashes from HF."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
from experiments.phase3.fetch15 import snapshot


def model():
    m=snapshot('05')
    m.MODEL='Qwen/Qwen3-4B-Instruct-2507'
    m.REV='cdbee75f17c01a7cc42f958dc650907174af0554'
    m.ROOT=m.ROOT.parent/m.MODEL.split('/')[-1]
    m.FILE_IDS={
        'LICENSE':(11343,'6634c8cc3133b3848ec74b9f275acaaa1ea618ab'),
        'config.json':(727,'6988f134db143052042f2bd6e0c897bc6a605189'),
        'generation_config.json':(238,'432531a002c181a19de338313d2375e9d7494d7e'),
        'merges.txt':(1671839,'20024bfe7c83998e9aeaf98a0cd6a2ce6306c2f0'),
        'model-00001-of-00003.safetensors':(3957900840,'75311d91bb08cf0b882913da464a1e722a31fb44db35208663487efb7a3d8ed6'),
        'model-00002-of-00003.safetensors':(3987450520,'0b48adbb1f60e901153d91907ba11ce63bd4b8b584482e730f48808d055dfba1'),
        'model-00003-of-00003.safetensors':(99630640,'7dd39ccca5e4de123c74c14af44c9bf2eb75df33b4614382af0134528e060d5d'),
        'model.safetensors.index.json':(32819,'4747b0297d3109f14db49886972e3369c9a00b2a'),
        'tokenizer.json':(11422654,'aeb13307a71acd8fe81861d94ad54ab689df773318809eed3cbe794b4492dae4'),
        'tokenizer_config.json':(9377,'51c1be0d9192e7f6e6596de71d0f07d58fbc32ac'),
        'vocab.json':(2776833,'4783fe10ac3adce15ac8f358ef5462739852c569'),
    }
    # Unlike the older snapshots this tokenizer is an LFS object.
    standard=m.valid
    def verified(path,name):
        if name!="tokenizer.json":
            return standard(path,name)
        size,sha=m.FILE_IDS[name]
        return path.is_file() and path.stat().st_size==size and hashlib.sha256(path.read_bytes()).hexdigest()==sha
    m.valid=verified
    return m


if __name__=='__main__':
    m=model()
    m.ROOT.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(m.download,m.FILE_IDS))
    print("Validated",m.MODEL,m.REV)
