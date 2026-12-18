"""CrossWOZ Request task. Holdout decoding is limited to role and content."""
from collections import Counter
from pathlib import Path
from zipfile import ZipFile
import hashlib
import json
import re

HERE=Path(__file__).resolve().parent
DATA=HERE.parents[1]/"data"/"crosswoz"
HASHES={
    "train":"b81f6a0845011bb4593d21dd58e2d76af4dd5d52e300ecc68cb8dee17ccc3cf8",
    "val":"b2b717990f6f0a1c98daaf5dc465e61d42f7de69c0d31e88e674275b1f34c94c",
    "test":"e57703894995211bba8638f130dc7df81e8992b71f3c05c10022ad23d6ca5310",
}


def check(x,msg):
    if not x:
        raise ValueError(msg)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def path(split):
    p=DATA/(split+".json.zip")
    check(digest(p)==HASHES[split],f"archive changed: {split}")
    return p


def training():
    with ZipFile(path("train")) as z:
        return json.loads(z.read("train.json"))


def candidates():
    counts=Counter()
    for rec in training().values():
        for turn in rec["messages"]:
            if turn["role"]=="usr":
                counts.update(a[2] for a in turn["dialog_act"] if a[0]=="Request")
    return [k for k,_ in counts.most_common()]


def decode_content(line):
    return json.loads(line.split(b":",1)[1].rstrip().removesuffix(b","))


def samples(split):
    """Read the fixed archives linewise. No outside key is decoded.
    The previous system text is only decoded at a following user turn.
    """
    mode=False
    dialogue=None
    content=None
    seen=set()
    with ZipFile(path(split)) as archive, archive.open(split+".json") as f:
        for line in f:
            if line.startswith(b'    "'):
                m=re.fullmatch(rb'    "([^"]+)": \{\s*',line)
                check(m and not mode,"changed dialogue boundary")
                dialogue=m[1].decode()
                check(dialogue not in seen,"duplicate dialogue")
                seen.add(dialogue)
            if line.startswith(b'        "messages": ['):
                check(not mode and dialogue is not None,"unexpected messages")
                idx=-1
                prev=None
                mode=True
                continue
            if not mode:
                continue
            if line.startswith(b'        ]'):
                mode=False
                continue
            if line.startswith(b'            {'):
                idx+=1
                content=None
                role=None
            elif line.startswith(b'                "content":'):
                content=line
            elif line.startswith(b'                "role":'):
                role=decode_content(line)
            elif line.startswith(b'            }'):
                check(role in ("sys","usr") and content is not None,"missing text")
                if role=="usr":
                    yield {"dialogue_id":dialogue,"turn":idx,
                           "current":decode_content(content),
                           "previous":decode_content(prev) if prev else ""}
                    prev=None
                else:
                    prev=content
        check(not mode and len(seen)>0,"unexpected archive")


def validate_reader_on_train():
    expected=[]
    for key,rec in training().items():
        turns=rec["messages"]
        for i,t in enumerate(turns):
            if t["role"]=="usr":
                expected.append(dict(dialogue_id=key,turn=i,current=t["content"],
                                     previous=turns[i-1]["content"] if i and turns[i-1]["role"]=="sys" else ""))
    check(expected==list(samples("train")),"content-only reader differs from training archive")
    return len(expected)


def parse(text,vocab):
    try:
        arr=json.loads(text)
    except (ValueError, RecursionError):
        return "INVALID"
    if type(arr) is not list or any(type(x) is not str or x not in vocab for x in arr):
        return "INVALID"
    return sorted(set(arr))


def system(vocab):
    common="、".join(x for x in vocab if not x.startswith("酒店设施-"))
    facilities="、".join(x.removeprefix("酒店设施-") for x in vocab if x.startswith("酒店设施-"))
    return f"""你是中文旅游对话标注员。只标注本轮用户向系统索取的所有信息项 Request，返回 JSON 字符串数组，禁止解释。
合法项：{common}。
询问酒店有无某种设施时输出“酒店设施-具体设施”，具体设施可用：{facilities}。
判断方法：只看用户要系统回答什么，上一句客服仅辅助指代。请求找一个或推荐某类地点、从候选中选哪家都标“名称”。已知的地点名称不标。用户自己给出的筛选条件和数值不标。询问某地附近有啥吃的、住的、玩的分别标“周边餐馆”“周边酒店”“周边景点”。多个问题都要标，仅感谢、确认、提供要求时输出 []。
例子：
麻烦推荐个评分高的免费景点。→["名称"]
这几家哪家有停车位？→["名称"]
这家店的地址和电话呢？→["地址","电话"]
周围有能吃饭的地方吗？→["周边餐馆"]
附近有什么景点和酒店？→["周边景点","周边酒店"]
请问这家酒店有健身房吗？→["酒店设施-健身房"]
人均多少钱？有啥招牌菜？→["人均消费","推荐菜"]
地铁从哪站上，在哪站下？→["出发地附近地铁站","目的地附近地铁站"]
行，那就选这个，谢谢！→[]
想要4分以上的。→[]"""


def render(row):
    return "上一句客服："+row["previous"]+"\n本轮用户："+row["current"]
