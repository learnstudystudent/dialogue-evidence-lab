"""Read small public research inputs directly, with pinned checksums.

No text or ranking is written to disk unless --cache is explicitly enabled.
"""
import csv
import hashlib
import io
import json
from collections import Counter, defaultdict
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
QREL = 'https://huggingface.co/datasets/BeIR/fever-qrels/resolve/64cd0e4ef9b63a88ac8e69d1133a2f649acd4745/'
RUN = 'https://huggingface.co/datasets/Kim-el/fever-ner/resolve/5220a0706ca15bc764eef144e790146762b7bd92/'
SOURCES = {
    'dev.jsonl': ('https://fever.ai/download/fever/shared_task_dev.jsonl',
                  'e89865bfe1b4dd054e03dd57d7241a6fde24862905f31117cf0cd719f7c78df7'),
    'dev.tsv': (QREL + 'dev.tsv',
                'da9e194997877531b338584b8f87bea7ef2e7b8b8ef8ccc6d692496e924632a5'),
    'test.tsv': (QREL + 'test.tsv',
                 '6599dab4e2189ca5eb5216546021710c06dc8bdd1a0c59cc1fa52129c6e038b3'),
    'bm25.json': (RUN + 'beir_pool.json',
                  '99e47dddd4bff9ee5933c6e01c0cb1989750d13498d89b4c2eb943a3f7fd2c9c')
}


def read(name, *, cache=False, offline=False):
    url, expected = SOURCES[name]
    path = HERE / '.cache' / name
    existing = path.exists()
    if existing:
        data = path.read_bytes()
    elif offline:
        raise FileNotFoundError(f"Missing {path}. Run once with --cache and network access.")
    else:
        with urlopen(url, timeout=90) as response:
            data = response.read(40_000_000)
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'Source checksum mismatch for {name}')
    if cache and not existing:
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
    return data.decode('utf-8')


def page_id(name):
    # Keep BEIR IDs byte-distinct. In particular, do NOT apply NFC.
    for old, new in (('-LRB-', '('), ('-RRB-', ')'), ('-LSB-', '['),
                     ('-RSB-', ']'), ('-COLON-', ':')):
        name = name.replace(old, new)
    return name


def group_indices(record, page):
    groups = tuple(frozenset(page_id(p) if page else (p, i) for _, _, p, i in g)
                   for g in record['evidence'])
    universe = sorted(frozenset.union(*groups))
    index = {item: j for j, item in enumerate(universe)}
    rows = tuple(frozenset(index[item] for item in g) for g in groups)
    return index, rows


def load_inputs(**flags):
    if not __debug__:
        raise RuntimeError('Run without -O so integrity checks remain active')
    records = [json.loads(line) for line in read('dev.jsonl', **flags).splitlines()]
    labels = Counter(record['label'] for record in records)
    assert labels == {'SUPPORTS': 6666, 'REFUTES': 6666, 'NOT ENOUGH INFO': 6666}
    assert len({r['id'] for r in records}) == len(records)
    records = {str(r['id']): r for r in records if r['label'] != 'NOT ENOUGH INFO'}
    split_ids = {}
    qrels = defaultdict(set)
    for split in ('dev', 'test'):
        split_ids[split] = set()
        reader = csv.reader(io.StringIO(read(split + '.tsv', **flags)), delimiter='\t')
        assert next(reader) == ['query-id', 'corpus-id', 'score']
        for q, d, s in reader:
            assert s == '1' and d not in qrels[q]
            qrels[q].add(d)
            split_ids[split].add(q)
        assert len(split_ids[split]) == 6666
    assert not split_ids['dev'] & split_ids['test']
    assert records.keys() == qrels.keys()
    for q, r in records.items():
        assert group_indices(r, True)[0].keys() == qrels[q], q

    run = json.loads(read('bm25.json', **flags))
    pool = run['pool']
    assert pool.keys() == set(run['qids']) == split_ids['test']
    assert len(run['qids']) == len(pool)
    for ranking in pool.values():
        assert len(ranking) == len({p for p, _ in ranking}) == 100
        assert all(a[1] >= b[1] for a, b in zip(ranking, ranking[1:]))
    return records, split_ids, qrels, pool
