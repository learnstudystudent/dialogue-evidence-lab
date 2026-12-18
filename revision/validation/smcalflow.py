"""Small program-derived probe. Does NOT evaluate future binding or calendar actions."""
import argparse
import hashlib
import json
import re
import urllib.request
import zipfile
from pathlib import Path

BASE = Path(__file__).resolve().parents[1] / "data"
URL = ("https://raw.githubusercontent.com/microsoft/task_oriented_dialogue_as_dataflow_synthesis/"
       "bbd16fe69687b1052a7b5937ee7d20b641f2e642/datasets/SMCalFlow-2.0/")
HASHES = {"train": "2beb5fd51056999051081300aea33fdf228378fa214f915f6167cb4924e23d28",
          "valid": "934630242caadae80a0702e940f09ccec9f9f94422a842df06e2c5b46cfbd0d8"}


def dataset(part, download=False):
    fn = part + ".dataflow_dialogues.jsonl.zip"
    path = BASE / fn
    if not path.exists() and download:
        BASE.mkdir(exist_ok=True)
        with urllib.request.urlopen(URL + fn, timeout=90) as f:
            payload = f.read()
        if hashlib.sha256(payload).hexdigest() != HASHES[part]:
            raise ValueError("unexpected dataset hash")
        path.write_bytes(payload)
    if not path.exists():
        raise FileNotFoundError(f"{path} missing. Rerun with --download.")
    if hashlib.sha256(path.read_bytes()).hexdigest() != HASHES[part]:
        raise ValueError(f"unexpected hash for {path}")
    with zipfile.ZipFile(path) as z, z.open(fn[:-4]) as f:
        for line in f:
            yield json.loads(line)


# Only literal start-time constraints or an explicit start-offset expression.
# Reject multiple start constraints. Lispress is never supplied to classifiers.
CLOCK = re.compile(r"^\(Event\.start_\? \(DateTime\.time_\? \(\?= "
                   r"\((?:NumberAM|NumberPM|HourMinuteAm|HourMinutePm|HourMinuteMilitary)"
                   r"(?: \d+L){1,2}\)\)\)\)$")
REL = re.compile(r"^\(Event\.start_\? (?:\(DateTime\.time_\? )?\(\?= "
                 r"(?:\(DateTime\.time )?\((?:adjustByDuration|adjustByPeriodDuration|PeriodDurationBeforeDateTime) ")
DUR = re.compile(r"\(to(?:Minutes|Hours) \d+(?:\.\d+)?\)")


def extract_label(prog):
    s = re.sub(r'"(?:[^"\\]|\\.)*"', '""', prog)
    if s.count("(Event.start_? ") != 1:
        return None
    pos = s.index("(Event.start_? ")
    depth = 0
    for i in range(pos, len(s)):
        depth += (s[i] == "(") - (s[i] == ")")
        if not depth:
            node = s[pos:i + 1]
            if CLOCK.fullmatch(node):
                return 0
            if REL.match(node) and DUR.search(node):
                return 1
            return None
    return None


def records(part, download):
    rows, dialogues, turns = [], 0, 0
    for dialogue in dataset(part, download):
        dialogues += 1
        for turn in dialogue["turns"]:
            turns += 1
            if turn["skip"]:
                continue
            y = extract_label(turn["lispress"])
            text = " ".join(turn["user_utterance"]["original_text"].casefold().split())
            if y is not None and text:
                rows.append((text, y))
    counts = dict(dialogues=dialogues, all_turns=turns, selected=len(rows),
                  offset=sum(y for _, y in rows))
    return rows, counts


def evaluate(y, preds):
    tp = sum(a == b == 1 for a, b in zip(y, preds))
    tn = sum(a == b == 0 for a, b in zip(y, preds))
    fn, fp = sum(y) - tp, len(y) - sum(y) - tn
    def f1(n):
        return 2*n/(2*n + fp + fn) if 2*n+fp+fn else 0
    return dict(tp=tp, fp=fp, tn=tn, fn=fn, accuracy=round((tp+tn)/len(y), 4),
                offset_recall=round(tp/(tp+fn), 4), offset_f1=round(f1(tp), 4),
                macro_f1=round((f1(tp)+f1(tn))/2, 4))


def run(download):
    import sklearn
    from sklearn.pipeline import make_pipeline
    from sklearn.feature_extraction.text import TfidfVectorizer
    from sklearn.svm import LinearSVC

    train, tr = records("train", download)
    valid, va = records("valid", download)
    seen = set(x for x, _ in train)
    filtered = [(x, y) for x, y in valid if x not in seen]
    x, y = zip(*filtered)
    model = make_pipeline(TfidfVectorizer(analyzer="char_wb", ngram_range=(3, 5)),
                          LinearSVC(C=1.0, class_weight="balanced", dual=True, random_state=0))
    model.fit(*zip(*train))
    keyword = re.compile(r"\b(minutes?|hours?|mins?|hrs?|before|after|earlier|later|sooner)\b")
    systems = dict(always_clock=[0]*len(x), time_words=[int(bool(keyword.search(s))) for s in x],
                   char_svm=model.predict(x).tolist())
    return dict(task="classify SMCalFlow start expression, NOT enduring dependency",
                source=URL, sha256=HASHES, sklearn=sklearn.__version__, train=tr, valid=va,
                excluded_exact_overlap=len(valid)-len(x), scored=len(x), positives=sum(y),
                metrics={n: evaluate(y, preds) for n, preds in systems.items()})


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--download", action="store_true")
    cli.add_argument("--out", type=Path)
    args = cli.parse_args()
    s = json.dumps(run(args.download), indent=2)
    if args.out:
        args.out.write_text(s+"\n", encoding="utf-8")
    print(s)
