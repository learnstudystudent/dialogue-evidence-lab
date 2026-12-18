"""Replay one archived, model-generated edit against the exact DAG. No model needed."""
import argparse
from phase2.score import read, DATA, PRED
from engine.linear import compile_linear
from engine.intent import propose


def run(key):
    inputs=read(DATA,"multi_inputs")
    if key not in inputs:
        raise ValueError("use M000..M047")
    row=inputs[key]
    prediction=read(PRED,"multi")[key]
    plan=compile_linear(row["values"],row["parents"],[row["target"]],len(row["names"]))
    preview=propose(plan.state(),prediction["edits_raw"])
    print("案例",key,"· 本地预测回放")
    print("初始值",row["values"])
    print("各项的父字段及变动系数",row["parents"])
    print("改口",row["edit"])
    print("需要报告",row["target"])
    print("模型直接回答",prediction["direct_raw"])
    print("模型提取的改动",prediction["edits_raw"])
    print("预览",preview.status,preview.message)
    if preview.after:
        print("计算结果",str(preview.after.read()[row["target"]]))
    gold=read(DATA,"multi_gold")[key]
    print("核对用的正确改动",gold["edits"],"正确输出",gold["answer"])


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("case",nargs="?",default="M001")
    run(cli.parse_args().case)
