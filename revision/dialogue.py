"""Controlled Chinese scheduling example. No calendar writes, model or network."""
from __future__ import annotations

from dataclasses import dataclass
import re

from engine import Plan, clarify, compile_plan

NAME = r"[\u4e00-\u9fffA-Za-z_]{1,16}?"
TIME = r"(?:[01]?\d|2[0-3]):[0-5]\d"
FIXED = re.compile(fr"({NAME})(?:定在|固定在)({TIME})")
LINKED = re.compile(fr"({NAME})始终比({NAME})(早|晚)([0-9]{{1,4}})分钟")
EDIT = re.compile(fr"({NAME})(?:改到|保持在|固定在)({TIME})")
RESERVED = ("始终", "定在", "改到", "保持在", "不要", "取消", "没有", "如果", "或者", "不用", "不再", "别把")


def _name(s):
    if any(w in s for w in RESERVED):
        raise ValueError("字段名称中有保留词，请明确字段和约束")
    return s


def _clauses(text):
    return [s.strip() for s in re.split(r"[,，；;]", text.strip().removesuffix("。").replace("：", ":"))]


def _minutes(value):
    h, m = map(int, value.split(":"))
    return h*60+m


def clock(value):
    day, minute = divmod(value, 24*60)
    h, m = divmod(minute, 60)
    return (f"{day:+d}天 " if day else "") + f"{h:02d}:{m:02d}"


def parse_setup(text):
    """Parse explicitly fixed or continuously bound times. No implicit link guessing."""
    base, links, offsets = {}, {}, {}
    for clause in _clauses(text):
        f, g = FIXED.fullmatch(clause), LINKED.fullmatch(clause)
        if not f and not g:
            raise ValueError("请明确用“提醒固定在14:00”或“提醒始终比会议早60分钟”等格式")
        name = _name((f or g).group(1))
        if name in base or name in links:
            raise ValueError("重复字段 " + name)
        if f:
            base[name] = _minutes(f.group(2))
        else:
            links[name] = _name(g.group(2))
            offsets[name] = (-1 if g.group(3) == "早" else 1)*int(g.group(4))
    pending = dict(links)
    while pending:
        ready = [x for x, p in pending.items() if p in base]
        if not ready:
            raise ValueError("依赖成环或引用了未声明的字段")
        for name in ready:
            base[name] = base[pending.pop(name)] + offsets[name]
    return base, links


def parse_edits(text):
    updates = {}
    for clause in _clauses(text):
        m = EDIT.fullmatch(clause)
        if not m:
            raise ValueError("修改请用“会议改到17:00，提醒保持在14:00”等格式")
        name = _name(m.group(1))
        if name in updates:
            raise ValueError("同一轮指定了两次 " + name)
        updates[name] = _minutes(m.group(2))
    return updates


def _show(values):
    return "，".join(f"{u} {clock(v)}" for u, v in sorted(values.items()))


@dataclass(frozen=True)
class Session:
    """A direct assignment stays pinned until overwritten. No implicit unpin."""
    plan: Plan
    pins: tuple[tuple[str, int], ...] = ()

    @classmethod
    def start(cls, text, targets, compact=False):
        values, parents = parse_setup(text)
        k = 1 if compact else max(1, len(values))
        return cls(compile_plan(values, parents, targets, k))

    def revise(self, text):
        pins = dict(self.pins)
        pins.update(parse_edits(text))
        updated = Session(self.plan, tuple(sorted(pins.items())))
        updated.outcomes()  # reject unknown fields before returning a new state
        return updated

    def outcomes(self):
        """Return determined times and grouped alternatives; never guess a binding."""
        if self.plan.k == 1:
            c = clarify(self.plan, dict(self.pins))
            return c.certain, tuple(q.options for q in c.questions)
        return self.plan.apply(dict(self.pins)), ()

    def describe(self):
        certain, questions = self.outcomes()
        parts = [_show(certain)] if certain else []
        for options in questions:
            parts.append("请确认希望的结果（" + " 或 ".join(map(_show, options)) + "）")
        return "。".join(parts)


def demo():
    setup = "会议定在15:00，预备会始终比会议早30分钟，提醒始终比预备会早30分钟"
    for compact in (False, True):
        d = Session.start(setup, ["提醒"], compact=compact)
        print("\n" + ("仅保留单改写信息" if compact else "保留依赖顺序"))
        print(setup, "→", d.describe())
        for edit in ("会议改到17:00", "预备会保持在14:30", "提醒固定在14:00"):
            d = d.revise(edit)
            print(edit, "→", d.describe())


if __name__ == "__main__":
    import argparse
    cli = argparse.ArgumentParser(description="只模拟明确绑定的日程，所有输入按同一天的本地分钟处理")
    cli.add_argument("--setup")
    cli.add_argument("--target", action="append")
    cli.add_argument("--edit", action="append", default=[])
    cli.add_argument("--compact", action="store_true")
    args = cli.parse_args()
    if not args.setup and not (args.target or args.edit or args.compact):
        demo()
    elif not args.setup or not args.target:
        cli.error("请同时指定 --setup 和至少一个 --target")
    else:
        try:
            d = Session.start(args.setup, args.target, args.compact)
            print(d.describe())
            for e in args.edit:
                d = d.revise(e)
                print(d.describe())
        except ValueError as err:
            cli.error(str(err))
