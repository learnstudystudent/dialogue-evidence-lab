"""Fixed prompts; no evaluation examples, answers or external calls."""
import json
import re

RULES = """你是中文表单编辑助手，只提取用户这一次真正要求直接写入的最终整数。
明确要求维持或锁定原值，也算直接写入。只是陈述现状、举例或提到已否决的建议不算。
同一项先后纠正，取最后确认值。自动跟随上游的间接变化不用列出。未提及的字段不要写。
不涉及字段写入时返回空编辑。如果需要修改但字段或数值无法唯一确定，单独输出 ?。
数字都按题目里的单位，不做推算。严格只输出答案，禁止解释或代码块。"""
TASKS = {
    "json": """输出一个 JSON 对象，仅列出用户直接指定的字段名与最终整数，键名须与给定字段完全一致。空编辑写 {}。""",
    "vector": """从左到右逐一判断字段列表里的每一项。明确指定的用最终整数，其余用 null。只输出一个等长的 JSON 数组，顺序与字段列表完全相同。""",
}
EXAMPLES = [
    (["竹签","彩纸","丝带"],[12,35,80],"竹签添到20根就行，彩纸请定死在35。丝带会按原先的设置自动变。", '{"竹签":20,"彩纸":35}', '[20,35,null]'),
    (["山顶","谷底","水边"],[33,17,25],"水边我刚说30米，不对，最后用26米。谷底22只是举例。", '{"水边":26}', '[null,null,26]'),
    (["小组甲","小组乙"],[15,10],"小组乙的名额是8个还是9个，我得问过同事才知道。", '?','?'),
    (["前室","后室"],[7,10],"把前室设成12的提议撤回，本轮不用改。", '{}', '[null,null]'),
]


def dump(x):
    return json.dumps(x, ensure_ascii=False,separators=(",",":"))


def message(names,values,setup,edit):
    return "\n".join((f"说明：{setup}",f"字段列表：{dump(names)}",f"原值：{dump(values)}",f"本轮用户：{edit}"))


def prompts(item, task):
    turns=[{"role":"system","content":RULES+"\n"+TASKS[task]}]
    for names,values,edit,obj,arr in EXAMPLES:
        turns.extend([{"role":"user","content":message(names,dict(zip(names,values)),"记录整数",edit)},
                      {"role":"assistant","content":obj if task=="json" else arr}])
    turns.append({"role":"user","content":message(item["names"],item["values"],item["setup"],item["edit"])})
    return turns


def parse(text,names,task):
    """Strict format. Invalid predictions cannot trigger a fallback."""
    def unique(kvs):
        result=dict(kvs)
        if len(result)!=len(kvs):
            raise ValueError("duplicate key")
        return result
    if text.strip() in ("?","？"):
        return "?"
    try:
        obj=json.loads(text,object_pairs_hook=unique)
    except (ValueError,RecursionError):
        return "INVALID"
    if task=="json":
        if type(obj) is not dict or not set(obj).issubset(names) or any(type(x) is not int for x in obj.values()):
            return "INVALID"
        return obj
    if type(obj) is not list or len(obj)!=len(names) or any(x is not None and type(x) is not int for x in obj):
        return "INVALID"
    return {name:x for name,x in zip(names,obj) if x is not None}


def literal_baseline(item):
    """Simple label-free baseline: nearest following integer in a short clause."""
    tokens=re.compile("|".join(re.escape(s) for s in sorted(item["names"],key=len,reverse=True))+
                      r"|[+-]?[0-9]+|[，。！？；、,;!?]")
    active=None
    result={}
    for found in tokens.finditer(item["edit"]):
        word=found.group()
        if word in item["names"]:
            active=word
        else:
            if active is not None and re.fullmatch(r"[+-]?[0-9]+",word):
                result[active]=int(word)
            active=None
    return result
