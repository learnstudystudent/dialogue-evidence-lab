"""Audit only the official KILT Wizard of Wikipedia development JSONL."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from urllib.request import urlopen

HOME = Path(__file__).resolve().parent
FILE = HOME / ".cache" / "wow-dev-kilt.jsonl"
URL = "https://dl.fbaipublicfiles.com/KILT/wow-dev-kilt.jsonl"
DIGEST = "bbf98ea3841f3454e189e69829d6c03149c2e7482b3feda0ea73acf547654c7b"
SIZE = 2418285


def load(public):
    cached = FILE.is_file()
    if cached:
        raw = FILE.read_bytes()
    elif public:
        with urlopen(URL, timeout=45) as response:
            raw = response.read(SIZE + 1)
    else:
        raise FileNotFoundError(f"Missing {FILE}. Use --public to fetch the WoW dev file.")
    if len(raw) != SIZE or sha256(raw).hexdigest() != DIGEST:
        raise ValueError("unexpected KILT WoW development file")
    if not cached:
        FILE.parent.mkdir(exist_ok=True)
        FILE.write_bytes(raw)
    return [json.loads(line) for line in raw.splitlines()]


def measure(rows):
    counts = Counter(dict.fromkeys((
        "rows", "rows_with_page_provenance", "rows_without_page_provenance",
        "single_page", "two_or_more_pages", "three_or_more_pages",
        "multiple_distinct_groups", "multiple_minimal_groups",
        "exactly_one_output_and_one_provenance_entry", "C_exact_among_two_or_more_pages"
    ), 0))
    seen = set()
    for row in rows:
        rid, outputs = row["id"], row["output"]
        if rid in seen or not isinstance(outputs, list):
            raise ValueError("duplicate example id or malformed output list")
        seen.add(rid)
        counts["rows"] += 1
        family = set()
        for output in outputs:
            sources = output.get("provenance", [])
            if not isinstance(sources, list):
                raise ValueError("malformed provenance")
            group = frozenset(str(p["wikipedia_id"]).strip() for p in sources)
            if not all(page.isascii() and page.isdigit() for page in group):
                raise ValueError("invalid Wikipedia page id")
            if group:
                family.add(group)
        if not family:
            counts["rows_without_page_provenance"] += 1
            continue
        counts["rows_with_page_provenance"] += 1
        counts["exactly_one_output_and_one_provenance_entry"] += int(
            len(outputs) == 1 and len(outputs[0]["provenance"]) == 1)
        n = len(frozenset.union(*family))  # union before removing redundant supersets
        mins = {g for g in family if not any(h < g for h in family)}
        counts["single_page"] += int(n == 1)
        counts["two_or_more_pages"] += int(n >= 2)
        counts["three_or_more_pages"] += int(n >= 3)
        counts["multiple_distinct_groups"] += int(len(family) > 1)
        counts["multiple_minimal_groups"] += int(len(mins) > 1)
        if n >= 2:
            counts["C_exact_among_two_or_more_pages"] += int(len(mins) == 1 or n == 2)
    eligible = counts["two_or_more_pages"]
    return dict(counts=counts, unique_ids=len(seen),
                C_exact_rate_among_two_or_more_pages=(
                    counts["C_exact_among_two_or_more_pages"] / eligible if eligible else None))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public", action="store_true", help="fetch only the WoW dev file if absent")
    parser.add_argument("--write", action="store_true", help="rebuild the aggregate JSON")
    args = parser.parse_args()
    report = measure(load(args.public))
    report["source"] = dict(dataset="KILT Wizard of Wikipedia", split="dev", url=URL,
                            bytes=SIZE, sha256=DIGEST,
                            catalog="https://github.com/facebookresearch/KILT#kilt-data-catalogue",
                            kilt_license="https://github.com/facebookresearch/KILT/blob/main/LICENSE",
                            wow_license="https://github.com/facebookresearch/ParlAI/blob/main/parlai/tasks/wizard_of_wikipedia/README.md")
    payload = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    dest = HOME / "summary.json"
    if args.write:
        dest.write_bytes(payload)
    if dest.read_bytes() != payload:
        raise ValueError("aggregate differs from saved results")
    print("PASS", dict(report["counts"]))


if __name__ == "__main__":
    main()
