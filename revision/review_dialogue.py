"""Offline command-line preview. Integers are absolute values and null cancels a pin."""
import argparse
import json
from pathlib import Path
from engine.review import audit


def parse(raw):
    def unique(pairs):
        m=dict(pairs)
        if len(m)!=len(pairs):
            raise ValueError("有重复键")
        return m
    return json.loads(raw,object_pairs_hook=unique)


def main():
    ap=argparse.ArgumentParser(description="检查一份对话改写草案，生成最少确认字段和反例")
    ap.add_argument("request",type=Path,nargs="?",default=Path(__file__).parent/"examples"/"order.json")
    ap.add_argument("--answers",type=Path,help="已确认的字段与最终整数，null 表示恢复原公式")
    ap.add_argument("--scope",choices=("outputs","bindings"))
    ap.add_argument("--budget",type=str,help="最多后续改几项，可用 all")
    ap.add_argument("--json",action="store_true")
    ap.add_argument("--interactive",action="store_true")
    args=ap.parse_args()
    try:
        spec=parse(args.request.read_text("utf-8-sig"))
        answers={} if args.answers is None else parse(args.answers.read_text("utf-8-sig"))
        if args.scope:
            spec["scope"]=args.scope
        if args.budget is not None:
            spec["budget"]=None if args.budget=="all" else int(args.budget)
        while True:
            r=audit(spec,answers)
            if args.json:
                print(json.dumps(r,ensure_ascii=False,indent=2))
                return
            print("当前目标预览",r["outputs"])
            print("未确认字段",r["unresolved"],"本次建议核对",r["ask"])
            plan=r["plan"]
            print("最少核对成本" if plan["exact"] else "可行成本上界",plan["cost"])
            w=r["counterexample"]
            if w:
                print("一个会改变目标的组合",w["chain"])
                print("草案结果",w["nominal"],"另一个结果",w["candidate"])
                print("P 表示换一种字段解释，U 表示两边共同执行后续指令，release 表示恢复原公式。")
            elif r["unresolved"]:
                print("这些备选不会改变所选目标，字段的原始要求仍可能不同。")
            if not args.interactive or not r["ask"]:
                for item in r["questions"]:
                    print("·",item["prompt"])
                print(*r["assumptions"],sep="\n")
                return
            for question in r["questions"]:
                while True:
                    answer=input(question["prompt"]+"  [回车确认 / 整数 / null 恢复 / q 退出] ").strip()
                    if answer=="q":
                        return
                    try:
                        val=question["suggested"] if not answer else None if answer=="null" else int(answer)
                    except ValueError:
                        print("请输入整数、null、q 或直接回车。")
                        continue
                    answers[question["field"]]=val
                    break
    except (ValueError,TypeError,OSError,EOFError) as e:
        ap.error(str(e))


if __name__=="__main__":
    main()
