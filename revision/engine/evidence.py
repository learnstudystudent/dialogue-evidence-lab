"""Independent, inspectable evidence for explicit integer bindings in Mandarin.

The input is the current instruction and a field schema. The graph, predicted
answer, examples, group, file names, and reference edits are never inputs.
This module prepares a preview or a review request. It performs no action.
"""
from dataclasses import dataclass
import re
from typing import Mapping

_NORMAL = str.maketrans("０１２３４５６７８９＋－−", "0123456789+--")
_DIGITS = dict(zip("零一二三四五六七八九", range(10))) | {"两":2, "〇":0}
_NUM = re.compile(r"[+\-正负]?(?:\d+|[零一二三四五六七八九两〇十百千]+)")
_BREAK = re.compile(r"[，,。；;！!\n]")
_VOID = re.compile(r"作废|撤回|取消|撤销|收回|不算(?:数)?|算了|忽略|别算|当我没说|不要了|不用了|划掉|不采纳|只是(?:举例|例子)|说错了")
_NOMOD = re.compile(r"(?:别|不(?:要|用|必|再|需要)?|无需|请勿|勿)(?:单独|另行|再|去|手动|主动)?(?:动|调|改|设|锁|固定|指定|填|管|更新|碰|写|给|覆盖)|随(?:它|其|着|上游|系统)|跟(?:随|着)|联动|自动(?:算|调整|计算|变)|按(?:规则|公式)|让它(?:算|自己)|不干预|照常算|不参与")
_HOLD = re.compile(r"保持|保留|维持|照旧|原值|不变|不动|锁(?:死|定|住|在)?|固定|仍(?:旧|然)?(?:是|为|用|取|按)|还是|沿用|照原|留在|维持原样|不许变|不要变")
_LINK = re.compile(r"改|取|设|调|变成|定|锁|填|要|用|为|是|放|给|写|等于|换|按|到|保持|保留|维持|仍|留|输入|更新|指定|最终|落在|纠正|修正|[=＝:：→]")
_PAST = re.compile(r"原先|原来|之前|起初|此前|曾经|先前|先是|计划|打算|准备|考虑|比如|例如|假设|上次|昨天|本来|最初|旧值|原值(?:是|为)|草案|提过|预案|曾想|说过")
_FIX = re.compile(r"最终|最后|实际|现在|这次|本次|改(?:成|为|到)|应(?:该)?[为是]|更正|调整为|真正|确认|就按|确定|以.+为准|还是用|只(?:将|把|改|设)|重新|改口|新值|正确|转为|换成|而是|定为|重设")
_FOLLOW = re.compile(r"^[\s：:，,]*?(?:不对|说错|错了|而是|还是|应[为是]|是|改|设|定|再|新|请改|就|最终|最后|纠正|更正|换|保留|保持|仍|用|取|实际|锁|固定|统一|对了|准确|确定|现在|按|以|给|调|填|值|直接|变|数字|别|不要|不|为|[+\-\d])")
_UNCLEAR = re.compile(r"或者|或是|二选一|任选|还(?:没|未)定|没(?:有)?(?:想|定|决定|确定|说清|指定)好?|不知道|未确定|不确定|看情况|随便|任选|随你|你决定|你看着|你来定|没想好|待定|暂不确定|都可以|都行|任意一个|其中(?:一|某)个|哪个|哪项|多少合适|合适的(?:数|值)|差不多|适当|任选|要么|还是.{0,15}[?？]")
_DELTA = re.compile(r"(?:加|减|增加|减少|多|少|提高|降低|上调|下调|升高|下降|调高|调低|翻)(?!到|至|为|成)[了个\s]*[+\-负\d零一二两三四五六七八九十]|(?:\d+|[一二两三四五六七八九十]+)倍|[0-9]\.[0-9]|百分之|[%％]|至少|最多|不低于|不超过|[0-9]\s*[~～至或/]\s*[0-9]")
_ORNUM = re.compile(r"[0-9一二三四五六七八九十两]\s*(?:或者?|还是|和|、|/)\s*[+\-负]?[0-9一二三四五六七八九十两]")


def _number(token):
    sign = -1 if token[:1] in {"-", "负"} else 1
    s = token.lstrip("+-负正")
    if s.isdecimal():
        return sign*int(s)
    if all(ch in _DIGITS for ch in s):
        return sign*int("".join(str(_DIGITS[ch]) for ch in s))
    n, pending, power = 0, None, 10000
    for ch in s:
        if ch in _DIGITS:
            if pending not in (None, 0):
                raise ValueError("ambiguous Chinese number")
            pending = _DIGITS[ch]
        else:
            q = {"十":10, "百":100, "千":1000}[ch]
            if q >= power:
                raise ValueError("unexpected Chinese numeral order")
            n += (1 if pending is None else pending)*q
            pending, power = None, q
    return sign*(n+(pending or 0))


@dataclass(frozen=True)
class Evidence:
    field: str
    value: int | None
    start: int
    end: int
    quote: str
    reason: str


@dataclass(frozen=True)
class Reading:
    hypothesis: dict | str
    evidence: tuple[Evidence,...]
    unresolved: tuple[str,...]
    ambiguous: bool

    def compare(self, draft):
        if draft == "INVALID" or not isinstance(draft,dict) and draft != "?":
            return "invalid", ()
        if self.hypothesis == "?":
            return ("agree" if draft == "?" else "clarify"), ()
        if draft == "?":
            return "defer", tuple(sorted(self.hypothesis))
        changed = tuple(sorted(k for k in draft.keys() | self.hypothesis.keys()
                               if draft.get(k) != self.hypothesis.get(k)))
        if changed:
            return "conflict", changed
        if self.unresolved:
            return "incomplete", self.unresolved
        return "agree", ()


def read_edit(edit: str, values: Mapping[str, int]) -> Reading:
    """Use only field mentions, original integer values and the latest utterance."""
    if type(edit) is not str or len(edit)>16384 or not values or any(
            type(n) is not str or not n or type(v) is not int for n,v in values.items()):
        raise ValueError("expected a short edit and a nonempty integer field map")
    names = sorted(values, key=lambda x:(-len(x),x))
    name_re = re.compile("|".join(map(re.escape,names)))
    message = edit.translate(_NORMAL)
    events, guesses, uncertain = [], {}, set()
    current = []
    ambiguous = False
    def record(k, v, a, b, why):
        events.append(Evidence(k,v,a,b,edit[a:b],why))
        uncertain.discard(k)
        if v is None:
            guesses.pop(k,None)
        else:
            guesses[k] = v

    prev = 0
    for stop in [m.start() for m in _BREAK.finditer(message)]+[len(message)]:
        offset, prev = prev, stop+1
        part = message[offset:stop]
        if not part.strip():
            continue
        refs = list(name_re.finditer(part))
        if len(refs)>1 and re.search(r"分别|依次|对应",part):
            nums = list(_NUM.finditer(part[refs[-1].end():]))
            if (len(nums)==len(refs) and not _DELTA.search(part)
                    and not re.search(r"或|还是|别动|不要|不确定",part)):
                try:
                    vals = [_number(m.group()) for m in nums]
                except ValueError:
                    vals = []
                if vals:
                    current = [r.group() for r in refs]
                    for field,v in zip(current,vals):
                        record(field,v,offset,stop,"ordered")
                    continue
        if not refs and _VOID.search(part) and current:
            for field in current:
                record(field,None,offset,stop,"cancel")
            continue
        if _UNCLEAR.search(part) or _ORNUM.search(part) or (
                len(refs)>=2 and re.search(r"或|还是|任选|挑一|选一|之一|一个|有一项|其中|任一|选个|挑个", part)):
            if not _VOID.search(part):
                ambiguous = True
        if refs:
            current = list(dict.fromkeys(m.group() for m in refs))
            chunks = []
            for idx,m in enumerate(refs):
                start = 0 if not idx else m.start()
                end = refs[idx+1].start() if idx+1<len(refs) else len(part)
                chunks.append((m.group(),start,end,m.start(),m.end()))
        elif len(current)==1 and (_FOLLOW.search(part) or _NOMOD.search(part)):
            chunks = [(current[0],0,len(part),0,0)]
        else:
            continue
        carry = []
        for k,left,right,ks,ke in chunks:
            before, after = part[left:ks],part[ke:right]
            line = before+after
            a,b = offset+left,offset+right
            if _VOID.search(line) and not re.search(r"(?:作废|取消|撤销|撤回|不算|说错了).{0,10}(?:改|重|现在|最终|定为|是|而是)",line):
                record(k,None,a,b,"cancel")
                continue
            if _NOMOD.search(line) and not re.search(r"(?:改|设|定|调)(?:到|至|成|为).{0,3}\d+.*(?:不联动|不跟随)|^(?:就|先|仍|还|都)?不动[。！! ]*$",line):
                record(k,None,a,b,"indirect")
                continue
            if _DELTA.search(after):
                uncertain.add(k)
                continue
            nums = [m for m in _NUM.finditer(after)
                    if not (m.group() in {"一","两"} and (
                      after[m.end():].startswith(("起","样","个","下","点","律","直","项","切","并","次","致","会")) or
                      after[:m.start()].endswith(("统","唯","第","另","选"))))]
            if not nums and len(refs)>1 and re.fullmatch(r"[\s和跟、与及以及还有同或/]*",after):
                carry.append(k)
                uncertain.add(k)
                continue
            if _PAST.search(line) and not (_FIX.search(after) and (
                    len(nums)>=2 or _FIX.search(before.split("现在")[-1]) or
                    re.search(r"现在|最后|最终|实际|本次|这次|更正",line))):
                record(k,None,a,b,"past")
                continue
            if re.search(r"不要|不是|别(?:改|设|用|取)|并非|不取|不用|不设|不选|不要再",line) and not (
                    len(nums)>1 and _FIX.search(after[nums[0].end():])):
                if not _HOLD.search(line):
                    record(k,None,a,b,"negated")
                    continue
            if not nums and _HOLD.search(line):
                for field in carry+[k]:
                    record(field,values[field],offset if carry else a,b,"hold")
                carry.clear()
                continue
            if not nums:
                uncertain.add(k)
                continue
            if len(nums)>1 and not (
                    _FIX.search(after[nums[0].end():]) or
                    re.search(r"从|原|不是|而是|[→]|变|至|到|换|修|不要|改|写错",after)):
                uncertain.add(k)
                continue
            chosen = nums[-1]
            prefix = after[:chosen.start()].strip(" 的值数是：:=＝“”'\"")
            if prefix and not _LINK.search(prefix+before) and len(prefix)>3:
                uncertain.add(k)
                continue
            try:
                val = _number(chosen.group())
            except ValueError:
                uncertain.add(k)
                continue
            for field in carry+[k]:
                record(field,val,offset if carry else a,b,"absolute")
            carry.clear()
    if not guesses and not events:
        ambiguous = True
    return Reading("?" if ambiguous else guesses,tuple(events),tuple(sorted(uncertain)),ambiguous)


def decision(edit, values, draft, check=None):
    """Frozen audit policies. 'alert' is a review flag, never an automatic action."""
    reading = read_edit(edit,values)
    status, fields = reading.compare(draft)
    alerted = status != "agree"
    return dict(source=reading.hypothesis,status=status,fields=fields,
                alert=alerted, discrepancy=status in ("conflict","clarify"),
                double=check != draft, either=alerted or check != draft,
                preview="?" if alerted else draft)
