"""Model-independent proposal adapter. Nothing is applied to an external system."""
from dataclasses import dataclass
import json

from .linear import State


@dataclass(frozen=True)
class Proposal:
    before: State
    after: State | None
    status: str
    message: str

    def changes(self):
        """Preview values only. Pinned unchanged fields are kept in after.pins."""
        if self.after is None:
            return {}
        current = self.before.read()
        return {k:(current[k],v) for k,v in self.after.read().items() if v!=current[k]}


def parse_assignments(raw, valid_names):
    """Absolute integers only. Do not infer assignments from a generated explanation."""
    def unique(pairs):
        obj=dict(pairs)
        if len(obj)!=len(pairs):
            raise ValueError("duplicate assignment")
        return obj
    if type(raw) is not str or len(raw)>65536:
        raise ValueError("expected a short JSON object")
    try:
        cmd=json.loads(raw,object_pairs_hook=unique)
    except RecursionError as exc:
        raise ValueError("excessive nesting") from exc
    if type(cmd) is not dict or set(cmd)-set(valid_names) or any(type(x) is not int for x in cmd.values()):
        raise ValueError("provide known fields and integer absolute values")
    return cmd


def propose(state, raw, *, release=()):
    """Convert JSON or '?' to an immutable preview. Releases are explicit separate input."""
    if not isinstance(state,State):
        raise ValueError("state is required")
    if type(raw) is str and raw.strip() in ("?", "？"):
        return Proposal(state,None,"clarify","请明确这次要固定哪些字段，分别改到多少。")
    try:
        edits=parse_assignments(raw,dict(state.plan.baseline))
        new=state.revise(edits,release)
    except ValueError as ex:
        return Proposal(state,None,"invalid",str(ex))
    if not edits and new.pins==state.pins:
        return Proposal(state,None,"clarify","没有识别到明确修改。请指定字段和新值。")
    return Proposal(state,new,"preview","请核对指定值和联动结果。")


def interpret(state, utterance, extract):
    """extract(context) is supplied by the host. Never invoke an external endpoint by default."""
    if not isinstance(state,State) or not isinstance(utterance,str) or not utterance.strip():
        raise ValueError("state and nonempty utterance required")
    context=dict(utterance=utterance,fields=[name for name,_ in state.plan.baseline],
                 pinned={j:str(v) for j,v in state.pins},
                 outputs={j:str(v) for j,v in state.read().items()},
                 contract="仅返回明确指定字段到绝对整数值的 JSON 对象。包括明确保持的值，排除间接影响及作废提议。不确定只返回 ?。")
    return propose(state,extract(context))
