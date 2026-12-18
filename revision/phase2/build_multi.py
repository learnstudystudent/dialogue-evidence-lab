"""Multi-parent synthetic diagnostic. Labels from direct equations, not engine.linear."""
import hashlib
import json
from pathlib import Path
import random

# Fields in causal order. Coefficients (ab, ac, bc, ad, bd, cd) use deviations.
SPECS = [
    ("设计 排版 校对 交付", [10,15,30,40], (1,-1,1,1,-1,1)),
    ("录音 混音 字幕 上线", [10,15,30,40], (0,0,1,0,-1,1)),
    ("原料 人工 费用 合计", [30,20,5,55], (0,0,0,1,1,1)),
    ("库存 入库 出库 结余", [50,30,20,60], (0,0,0,1,1,-1)),
    ("来宾 工作人员 座位 餐盒", [40,8,48,50], (0,1,1,0,0,1)),
    ("场次 预留 普通票 总票", [10,20,90,110], (2,10,-1,0,1,1)),
    ("展板 桌子 箱子 车次", [12,22,31,40], (1,0,1,1,1,-1)),
    ("面料 辅料 工时 成本", [20,30,25,80], (-1,1,1,2,1,2)),
]

def build():
    result=[]
    for g,(labels,b,coef) in enumerate(SPECS):
        names=labels.split()
        a,c,d,t=names
        x,y,z,w=b
        base=dict(zip(names,b))
        parents={j:{} for j in names}
        for (src,dst),v in zip([(a,c),(a,d),(c,d),(a,t),(c,t),(d,t)],coef):
            if v:
                parents[dst][src]=v
        edits=[
          (f"把{a}改到{x+2}。",{a:x+2}),
          (f"{a}调到{x+2}，但{c}必须保留在{y}。",{a:x+2,c:y}),
          (f"{a}调到{x+2}，{c}仍指定为{y}，同时把{d}锁在{z}。",{a:x+2,c:y,d:z}),
          (f"请将{d}设为{z-3}，另把{a}改为{x+1}。",{a:x+1,d:z-3}),
          (f"原来准备把{c}设成{y+7}，这个想法作废。只改{a}，新值为{x-1}。",{a:x-1}),
          (f"我要{c}取{y+4}，{t}保持在{w}，{a}取{x+2}。",{c:y+4,t:w,a:x+2}),
        ]
        setup="原始数值和各项变动系数如表。指定值优先，未指定项按上游相对原值的变化乘系数并相加，再加回自己的原值。"
        for scenario,(edit,pins) in enumerate(edits):
            live={}
            for j in names:
                live[j]=pins[j] if j in pins else base[j]+sum(
                    (live[src]-base[src])*m for src,m in parents[j].items())
            row=dict(setup=setup,edit=edit,names=names,values=base,parents=parents,target=t)
            result.append((row,dict(answer=live[t],edits=pins,group=g,scenario=scenario)))
    random.Random(19382).shuffle(result)
    for i,(r,y) in enumerate(result):
        r["id"]=y["id"]=f"M{i:03d}"
    return zip(*result)

if __name__=="__main__":
    for name,rows in zip(["multi_inputs","multi_gold"],build()):
        raw = "".join(json.dumps(r,ensure_ascii=False)+"\n" for r in rows).encode()
        f=Path(__file__).parent/(name+".jsonl")
        if f.exists() and f.read_bytes()!=raw:
            raise ValueError("pre-existing dataset differs")
        f.write_bytes(raw)
        print(name,len(rows),hashlib.sha256(raw).hexdigest())
