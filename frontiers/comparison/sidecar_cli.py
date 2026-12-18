"""End-to-end smoke test of the export / evaluation boundary; no network."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys
from sidecar import SCHEMES

HERE=Path(__file__).resolve().parent


def check(tmp,*cmd,expect=0):
    r=subprocess.run([sys.executable,"-B","-X","utf8",str(HERE/"sidecar.py"),*cmd],
                     cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if r.returncode!=expect:
        raise ValueError((cmd,r.returncode,r.stderr))
    if expect==0:
        return json.loads(r.stdout)


if __name__=="__main__":
    with TemporaryDirectory(prefix="evidence-cli-") as t:
        root=Path(t)
        raw=root/"labels.json"
        spec=root/"ranking.json"
        spec.write_bytes(json.dumps({"universe":{"q":["b","a","c"]},"left":{"q":["a","b"]},
                                     "right":{"q":["b","c"]}}).encode())
        expected=check(root,"demo")
        for name in ("auto",)+SCHEMES:
            raw.write_bytes(b'{"q":[["a","b"],["a","c"]]}')
            out=root/(name+".bin")
            options=[] if name=="auto" else ["--scheme",name]
            v=check(root,"encode",raw,out,*options)
            if v["bytes"]!=out.stat().st_size:
                raise ValueError("wrong encoded size")
            before=out.read_bytes()
            check(root,"encode",raw,out,*options,expect=2)
            if out.read_bytes()!=before:
                raise ValueError("already present file changed")
            raw.unlink()
            got=check(root,"compare",out,spec,"--cutoff","2")
            if got!=expected["exact" if name=="auto" else name]:
                raise ValueError("bad CLI response")
        spec.write_text('{"universe": {}, "left": {}, "right": {}}',encoding="utf8")
        check(root,"compare",out,spec,expect=2)
        print("PASS",len(SCHEMES)+1,"schemes incl. auto, no source labels available at comparison")
