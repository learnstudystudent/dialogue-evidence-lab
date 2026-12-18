"""Check the completely offline HTML lab against its source reports.

    python -B -X utf8 next/test_portal.py
    python -B -X utf8 next/test_portal.py --browser
    python -B -X utf8 next/test_portal.py --browser --api

The default checks need only the Python standard library. --browser adds
Playwright, a locally available Chromium or Chrome, and independent enumeration
of small transport problems. --api also compares the Python endpoint API
(NumPy and Numba). No model weights, server or data cache are needed.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import itertools
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parent
PAGE = ROOT / 'index.html'
SCRATCH = ROOT / 'tmp/ui'
CAP = 'cap_F_words'


def source(key):
    return json.loads((ROOT / (key + '.json')).read_bytes())


def repair_material():
    """Preserve pre/post costs and the separation between train and dev."""
    sample = source('passage/example')
    zero = dict(paragraphs=[
        dict(id='note-1', words=[8, 8], candidate=[1, 2], selected=[1, 2], score=0),
        dict(id='note-2', words=[7, 9], candidate=[1, 2], selected=[1], score=45),
        dict(id='note-3', words=[9, 7], candidate=[1, 2], selected=[1], score=45),
        dict(id='note-4', words=[8, 8], candidate=[1], selected=[], score=95),
    ])
    empty = dict(paragraphs=[
        dict(id='clip-1', words=[8, 7, 5], candidate=[1, 2], selected=[1], score=20),
        dict(id='clip-2', words=[10, 9], candidate=[1, 2], selected=[2], score=11),
        dict(id='clip-3', words=[8, 9], candidate=[1], selected=[], score=12),
    ])
    archive = source('confirm/results')
    audit = source('confirm/audit')
    assert audit['independently_checked'] and archive['prediction_sha256'] == audit['trace_sha256']
    trial = archive['results']
    assert trial['n'] == audit['complete_coverage_turns'] == 1168 and trial['dialogs'] == 249
    assert [trial['methods'][m]['hits'] for m in ('F', 'keep.strict', 'direct')] == [42, 71, 69]
    comparison = trial['comparisons']['keep.strict minus F']
    assert (comparison['win'], comparison['loss']) == (29, 0)
    lo, hi = trial['comparisons']['keep.strict minus direct']['ci_dialog']
    assert lo <= 0 <= hi
    for method in trial['methods'].values():
        for unit in ('sentences', 'words'):
            assert round(method[unit] / trial['n'], 6) == method['avg_' + unit]
    dev = []
    repair = source('passage/repair')['results']
    old = source('fresh/results')['results']
    for kind in ('static.F', 'rolling.F'):
        row = repair[kind]
        original = row['summary']['original']
        fixed = row['summary']['keep.strict']
        pair = row['versus_original']['keep.strict']
        assert row['n'] == 399 and row['dialogs'] == 86
        assert original['hit'] == old[kind]['hits']['X.D']
        assert original['words'] == old[kind]['word_sum']['X.D']
        assert fixed['hit'] - original['hit'] == pair['win'] and pair['loss'] == 0
        assert all(fixed[k] == 0 for k in ('dropped', 'extra', 'sentence_increase', 'word_increase'))
        dev.append(dict(n=row['n'], before=original['hit'], after=fixed['hit'], empty=fixed['empty'],
                        words=[original['words'], fixed['words']],
                        sentences=[original['sentences'], fixed['sentences']], pair=pair))
    assert [(row['before'], row['after']) for row in dev] == [(17, 30), (35, 65)]
    return dict(examples=[sample, zero, empty], trial=trial, dev=dev)


def extra_studies():
    """Reconcile the reader with frozen retrieval and separate each rolling baseline."""
    def digest(path):
        return sha256((ROOT / path).read_bytes().replace(b'\r\n', b'\n')).hexdigest()

    reader, audit = source('reader/results'), source('reader_audit/audit')
    lock, spans = source('reader/lock'), source('reader_audit/logits')
    assert lock['model'] == 'adc3b06f79f797d1c575d5479d6f5efe54a9e3b4'
    assert digest('reader/PROTOCOL.md') == lock['files']['reader/PROTOCOL.md']
    assert digest('reader/lock.json') == reader['lock_sha256']
    assert digest('reader/results.json') == audit['reader_sha256'] == spans['source_sha256']
    datasets = {}
    for corpus, split, n, dialogs in (('quac', 'all', 4935, 993), ('coqa', 'strict', 2588, 487)):
        result, check = reader['results'][corpus], audit['datasets'][corpus]
        positions, answers = check['positions'], reader['answers'][corpus]
        exact = spans['datasets'][corpus]
        assert check['agrees_with_frozen_scores'] and exact['all_equal']
        assert positions['scored'] == result['n'] == n and result['dialogs'] == dialogs
        assert positions['nonfirst'] == answers['nonfirst'] == exact['questions']
        assert positions['contexts'] == answers['distinct_contexts'] == exact['contexts']
        assert positions['windows'] == answers['windows'] == exact['windows']
        assert positions['no_answers'] == 0 and result['confirm_lower_positive']
        upstream = source('fusion_transfer/' + corpus)[split]
        assert upstream['n'] == n and upstream['dialogs'] == dialogs
        models, contrasts = {}, {}
        assert set(result['models']) == {'F', 'X.I', 'O.D', 'X.D'}
        for name, row in result['models'].items():
            assert row['hits'] == upstream[CAP]['hits'][name]
            assert row['words'] == upstream[CAP]['word_sum'][name]
            assert round(100 * row['EM_count'] / n, 6) == row['EM']
            models[name] = {k: row[k] for k in ('F1', 'EM', 'EM_count')}
        for base in ('O.D', 'X.I', 'F'):
            pair = result['paired']['X.D minus ' + base]
            contrasts[base] = {}
            for kind in ('F1', 'EM'):
                metric = pair[kind]
                assert metric['win'] + metric['loss'] + metric['tie'] == n
                assert abs(models['X.D'][kind] - models[base][kind] - metric['delta']) < .0000011
                if kind == 'EM':
                    assert models['X.D']['EM_count'] - models[base]['EM_count'] == metric['win'] - metric['loss']
                ci = 'ci975' if (base, kind) == ('O.D', 'F1') else 'ci95'
                contrasts[base][kind] = dict(delta=metric['delta'], ci=metric[ci],
                                             win=metric['win'], loss=metric['loss'], tie=metric['tie'])
        assert contrasts['O.D']['F1']['ci'][0] > 0
        assert contrasts['X.I']['F1']['ci'][0] < 0 < contrasts['X.I']['F1']['ci'][1]
        assert models['X.I']['F1'] > models['X.D']['F1']
        datasets[corpus] = dict(n=n, dialogs=dialogs, models=models, contrasts=contrasts)
    assert audit['datasets']['coqa']['references']['yes_or_no_included'] == 849

    archive = source('rolling_confirm/results')
    roll_check, carry = source('rolling_confirm/audit'), source('rolling_confirm/carry')
    assert digest('rolling_confirm/seal.json') == archive['seal']
    assert digest('rolling_confirm/results.json') == roll_check['results_sha256'] == carry['sources']['results.json']
    assert digest('rolling_confirm/CARRY.md') == carry['sources']['CARRY.md']
    assert archive['prediction_sha256'] == roll_check['prediction_sha256']
    s = archive['summary']
    fixed, union = (s['configurations'][k] for k in ('fixed', 'union'))
    assert fixed == source('confirm/results')['results']
    assert fixed['n'] == union['n'] == carry['n'] == roll_check['turns'] == 1168
    assert fixed['dialogs'] == union['dialogs'] == roll_check['dialogues'] == 249
    hits = carry['hits']
    assert hits == dict(originalF=42, fixed=71, union=126, carry=80, direct0=133)
    assert hits['originalF'] == fixed['methods']['F']['hits'] == union['methods']['F']['hits']
    assert hits['fixed'] == fixed['methods']['keep.strict']['hits']
    assert hits['union'] == union['methods']['keep.strict']['hits']
    assert hits['direct0'] == s['direct0']['hits']
    assert union['methods']['keep.strict']['loses_protected_paragraphs'] == 0
    assert carry['slack']['ceiling'] == 81
    comparisons = dict(union=s['paired']['union.keep.strict minus fixed.keep.strict'],
                       carry=carry['paired']['carry minus fixed'],
                       direct0=carry['paired']['direct0 minus originalF'],
                       versusUnion=carry['paired']['direct0 minus union'],
                       versusF=union['comparisons']['keep.strict minus F'])
    for key, (after, before, win, loss) in {
            'union': ('union', 'fixed', 72, 17), 'carry': ('carry', 'fixed', 9, 0),
            'direct0': ('direct0', 'originalF', 100, 9), 'versusUnion': ('direct0', 'union', 20, 13),
            'versusF': ('union', 'originalF', 84, 0)}.items():
        pair = comparisons[key]
        assert (pair['win'], pair['loss']) == (win, loss)
        assert hits[after] - hits[before] == pair['net'] == win - loss
        assert round(100 * pair['net'] / fixed['n'], 6) == pair['pp']
    lo, hi = comparisons['versusUnion']['ci_dialog']
    assert lo < 0 < hi
    return dict(reader=datasets, rolling=dict(hits=hits, pairs=comparisons, ceiling=carry['slack']['ceiling']))


def fixed_catalog():
    """Show the prespecified InSCIt comparison before auxiliary observations."""
    raw, audit = source('fresh/results'), source('fresh/audit')
    assert raw['prediction_sha256'] == audit['prediction_sha256']
    n = raw['eligible']['n']
    assert (n, raw['eligible']['dialogs']) == (399, 86)
    d = dict(n=n, dialogs=raw['eligible']['dialogs'], catalog={})
    labels = {'semantic': 'X.D-O.D', 'item': 'X.D-X.I', 'marginal': 'X.D-X.M',
              'greedy': 'X.D-X.G', 'single': 'X.I-O.I', 'f': 'X.D-F',
              'bm': 'X.D-B', 'b5': 'X.D-B5', 'b10': 'X.D-B10',
              'both': 'X.D-W', 'r3': 'X.D-R3'}

    def tally(row):
        r = row['reachable']
        counts = [n, r['catalog'], r['catalog_and_budget'], r['X_pool_and_budget'],
                  row['hits']['X.D'], 0]
        parts = [a - b for a, b in zip(counts[:-1], counts[1:])]
        assert min(parts) >= 0 and sum(parts) == n
        if 'X_misses' in row:
            assert list(row['X_misses'].values()) == parts[:4]
        return parts

    for plan, name in [('limited', 'F'), ('ten', 'ten')]:
        a, b = [raw['results'][scope + '.' + name] for scope in ('static', 'rolling')]
        assert set(a['comparisons']) == set(labels.values())
        assert len(a['hits']) == len(b['hits']) == audit['checked_systems'] == 16
        rows = d[plan] = {}
        for key, ref in labels.items():
            new, old = ref.split('-')
            c = a['comparisons'][ref]
            rows[key] = dict(a=a['hits'][old], b=a['hits'][new], win=c['win'], loss=c['loss'],
                             ci=c['ci_dialog'], words=[round(a['word_sum'][m] / n, 6)
                                                       for m in (old, new)])
        d['catalog'][plan] = dict(fixed=a['hits'], stages=tally(a), extended=b['hits'],
                                  extra=tally(b), auxCI=b['comparisons']['X.D-O.D']['ci_dialog'])
    assert d['catalog']['limited']['stages'] == [313, 14, 18, 37, 17]
    assert d['limited']['semantic']['a'] == 13 and d['limited']['semantic']['ci'][0] < 0
    return d


def width_examples():
    """Read the endpoint inputs and exact probability formulas from two independent audits."""
    cases = runpy.run_path(str(ROOT / 'mixed/boundary.py'))['cases']
    lower = {4: [3, 4, 12, 14, 14, 14], 5: [3, 5, 10], 6: [1, 7, 18, 18, 19]}
    out = []
    for summary in source('boundary_audit/certificates'):
        h, r = summary['width'], summary['reduction']
        s, e, k = cases[h]
        q = summary['q']
        assert Fraction(q - 1, q) == Fraction(summary['real'])
        assert Fraction(q, q + 1) == Fraction(summary['pair'])
        sharp = [int(i) for i, times in r['sharp_A_weights'].items() for _ in range(times)]
        assert len(lower[h]) == len(sharp) == q
        out.append(dict(h=h, s=list(s), e=list(e), k=k, q=q, count=summary['nchoices'],
                        options=r['ordered_choices'], const=r['p_offset'], slope=r['p_direction'],
                        lower=lower[h], sharp=sharp, label=r['sharp_G_label']))
    return out


@lru_cache(maxsize=1)
def reference_points():
    """Permute labeled endpoints independently, then mix two archived strategies.

    The page uses direct sorted transport plus an affine formula. This verifier
    instead obtains both endpoint distributions from solver certificates and
    computes the two maxima on the complete action space with Fraction.
    """
    certs = runpy.run_path(str(ROOT / 'mixed/boundary.py'))['certificates']
    exact = {entry['instance']['width']: entry for entry in source('wide/certificates')}
    answer = {}
    for rule in width_examples():
        h, q, k = rule['h'], rule['q'], rule['k']
        solver = exact[h]
        inputs = solver['instance']
        assert solver['optimal'] and solver['total_mass'] == 6 and inputs['max_items'] == k
        assert inputs['start_mass'] == [rule['s'].count(i) for i in range(1, 7)]
        assert inputs['end_mass'] == [rule['e'].count(i) for i in range(1, 7)]
        initial = {''.join(map(str, r['selected'])): Fraction(r['probability'])
                   for r in solver['selection']}
        endpoint = {str(j): Fraction(v, certs[h][4]) for j, v in certs[h][5].items()}
        columns = rule['options']
        assert set(columns) == set(initial) | set(endpoint)
        laws = sorted({tuple(sorted(zip(rule['s'], perm))) for perm in itertools.permutations(rule['e'])
                       if all(0 <= r - l < h for l, r in zip(rule['s'], perm))})
        assert len(laws) == (22 if h == 6 else 14)
        actions = [set(c) for i in range(k + 1) for c in itertools.combinations(range(1, 7), i)]
        assert len(actions) == rule['count']
        positions = [actions.index(set(map(int, code))) for code in columns]
        m = [[sum(set(range(l, r + 1)) <= x for l, r in law) for x in actions] for law in laws]
        physical = [[max(v) - z for z in v] for v in m]
        pairwise = [[max(v[y] - v[x] for v in m) for x in range(len(actions))]
                    for y in range(len(actions))]
        special = actions.index(set(map(int, rule['label'])))
        for j in range(len(actions)):
            assert sum(physical[i-1][j] for i in rule['lower']) >= q - 1
            assert sum(physical[i-1][j] for i in rule['sharp']) + pairwise[special][j] >= q
        points = []
        for tick in range(101):
            t = Fraction(tick, 100)
            p = [(1-t) * initial.get(code, 0) + t * endpoint.get(code, 0) for code in columns]
            assert min(p) >= 0 and sum(p) == 1
            a = (1-t) / q + t / (q+1)
            assert p == [c + a * slope for c, slope in zip(rule['const'], rule['slope'])]

            def payoff(row):
                return sum(mass * row[i] for mass, i in zip(p, positions))

            true = max(map(payoff, physical))
            upper = max(map(payoff, pairwise))
            fixed = max(row[special] - payoff(row) for row in m)
            assert true == 1-a and true <= upper == q*a == payoff(pairwise[special])
            assert fixed <= true and fixed < upper
            points.append([list(map(str, p)), str(true), str(upper), str(fixed)])
        assert Fraction(points[-1][1]) - Fraction(points[0][1]) == Fraction(1, q * (q+1))
        answer[h] = points
    return answer


def summaries():
    """Preserve both the numerators and cluster intervals from real reports."""
    data = {}
    for name, file in [('strict', 'fusion_inductive'), ('pooled', 'fusion')]:
        src = source(file + '/results')
        d = data[name] = {}
        for plan, key in [('limited', CAP), ('ten', 'ten')]:
            b, rows = src[key], {}
            d[plan] = rows
            pairs = {'semantic': 'O.D', 'item': 'X.I', 'marginal': 'X.M', 'greedy': 'X.G'}
            if name == 'pooled':
                pairs.update(expand='S.D', score='C.D')
            for choice, original in pairs.items():
                a, x = [b['metrics'][t] for t in (original, 'X.D')]
                c = b['contrasts']['X.D_vs_' + original]
                lo = 'ci95_' if name == 'strict' else 'ci_'
                rows[choice] = dict(a=a['complete'], b=x['complete'],
                                    words=[a['mean_words'], x['mean_words']],
                                    win=c['win'], loss=c['loss'],
                                    ci=c[lo + 'dialogue'], doc=c[lo + 'docset'])
    primary = source('fusion_inductive/results')
    n = primary['n']
    for name in ('strict', 'pooled'):
        data[name].update(n=n, dialogs=primary['dialogues'], documents=primary['document_sets'])
    for name, key in [('quac', 'all'), ('coqa', 'strict')]:
        audited = source('transfer_audit/' + name)[key]
        orig = source('fusion_transfer/' + name)[key]
        m = audited['n']
        assert m == orig['n'] and audited['dialogues'] == orig['dialogs']
        d = data[name] = dict(n=m, dialogs=audited['dialogues'], documents=audited['articles'])
        for plan, budget in [('limited', CAP), ('ten', 'ten')]:
            b, rows = audited[budget], {}
            d[plan] = rows
            for variant, model in dict(semantic='O.D', item='X.I', marginal='X.M',
                                       greedy='X.G', expand='Xrestricted').items():
                a, x = [b['hits'][v] for v in (model, 'X.D')]
                c = b['comparisons']['X.D-' + model]
                if variant != 'expand':
                    orig_b = orig[budget]
                    assert (a, x) == (orig_b['hits'][model], orig_b['hits']['X.D'])
                    assert orig_b['comparisons']['X.D-' + model]['ci'] == c['dialog_ci']
                rows[variant] = dict(a=a, b=x,
                                     words=[round(b['word_sum'][v] / m, 6) for v in (model, 'X.D')],
                                     win=c['win'], loss=c['loss'],
                                     ci=c['dialog_ci'], doc=c['article_ci'])
    stress = source('history_stress/results')['by_budget']
    refit = source('history_train/results')['by_budget']
    d = data['history'] = dict(n=n, dialogs=primary['dialogues'])
    for plan, budget in [('limited', 'shared_blank_F'), ('ten', 'ten')]:
        rows = d[plan] = {}
        for variant, src, a, b in [
            ('semantic', stress, 'blank.O', 'blank.X'),
            ('match', refit, 'old.X', 'new.X'),
            ('trained', refit, 'new.O', 'new.X'),
            ('feedback', stress, 'blank.X', 'self.X'),
            ('record', stress, 'recorded.X', 'blank.X'),
        ]:
            s = src[budget]['all']
            assert n == s['n'] and d['dialogs'] == s['dialogs']
            c = s['comparisons'][b + '-' + a]
            rows[variant] = dict(a=s['hits'][a], b=s['hits'][b],
                                 words=[round(s['words'][k] / n, 6) for k in (a, b)],
                                 win=c['win'], loss=c['loss'], ci=c['ci_dialogue'])
    data['inscit'] = fixed_catalog()
    for scope in data.values():
        for plan in ('limited', 'ten'):
            for r in scope[plan].values():
                assert r['b'] - r['a'] == r['win'] - r['loss']
                assert 0 <= r['a'] - r['loss'] <= r['b'] <= scope['n']
                assert 0 <= scope['n'] - r['a'] - r['win'] <= scope['n']
    return data


def check_files(html, data):
    actual = json.loads(re.search(r'<script type="application/json" id="results">(.+?)</script>',
                                  html, flags=re.DOTALL)[1])
    assert data == actual, 'Embedded counts differ from source reports.'
    rules = json.loads(re.search(r'<script type="application/json" id="mixtures">(.+?)</script>',
                                 html, flags=re.DOTALL)[1])
    assert rules == width_examples(), 'Width certificates differ from source reports.'
    repair_info = json.loads(re.search(r'<script type="application/json" id="repairData">(.+?)</script>',
                                       html, flags=re.DOTALL)[1])
    assert repair_info == repair_material(), 'Whole-paragraph examples or outcomes differ from source files.'
    studies = json.loads(re.search(r'<script type="application/json" id="extraData">(.+?)</script>',
                                   html, flags=re.DOTALL)[1])
    assert studies == extra_studies(), 'Reader or rolling reports diverge from the offline page.'
    print('PASS frozen reader, retrieval counts, independent audit, rolling outcomes and distinct baselines')
    worker = runpy.run_path(str(ROOT / 'passage/preserve.py'))['repair']
    examples = [worker(row) for row in repair_info['examples']]
    assert [r['chosen'] for r in examples] == [['guide-1', 'guide-4'], ['note-1', 'note-2'], []]
    assert [r['selected_words'] for r in examples] == [57, 32, 0]
    print('PASS strict paragraph examples and separate InSCIt splits, BM25 held apart from dev')
    assert len(reference_points()) == 3
    print('PASS 303 exact mixtures, all feasible actions, independent wide-interval solver certificates')
    for path in re.findall(r'(?<!\w)href="([^"#]+)"', html):
        f = (ROOT / path).resolve()
        assert f.is_relative_to(ROOT) and f.is_file(), path
    assert not re.search(r'\b(?:src|href)="(?:https?:|//)|\b(?:fetch|eval)\s*\(', html)
    c = source('use/certificate')
    assert (c['n'], c['strictly_improved'], c['hits']['joint'], c['hits']['minimax'],
            c['zero_regret']['n'], c['zero_regret']['joint_hits']) == (3766, 531, 2013, 2011, 1541, 986)
    print('PASS embedded offline summaries, source cross-checks and local links')


def integer_tables(case):
    """Independent enumeration via multisets of end indices, row by row."""
    starts, ends, breaks = case['s'], case['e'], case['g']
    n = len(starts)
    left = ends.copy()
    path = []

    def walk(i):
        if i == n:
            if not any(left):
                yield tuple(path)
            return
        allowed = [j for j in range(i, min(n, i + 3))
                   if not any(i < cut <= j for cut in breaks)]
        for row in itertools.combinations_with_replacement(allowed, starts[i]):
            edges = [(i, j, row.count(j)) for j in set(row)]
            if row.count(i) != left[i] or any(left[j] < value for _, j, value in edges):
                continue
            original = len(path)
            for edge in sorted(edges):
                left[edge[1]] -= edge[2]
                path.append(edge)
            yield from walk(i + 1)
            for _, j, value in edges:
                left[j] += value
            del path[original:]

    return list(walk(0))


def inspect_solver(page, api=False):
    """Cross-check every budget in all four examples, plus random fibers."""
    import random
    if api:
        from select_evidence import recommend

    presets = page.evaluate('presets')
    base = source('example')
    for short, field in [('s', 'start_mass'), ('e', 'end_mass'), ('c', 'costs'),
                         ('k', 'max_items'), ('w', 'max_cost'), ('g', 'break_after')]:
        assert presets[0][short] == base[field]
    cases = presets.copy()
    rng = random.Random(20261216)
    for j in range(60):
        n = j % 6 + 3
        g = [u for u in range(1, n) if rng.random() < .15]
        s, e, c = [0] * n, [0] * n, [rng.randrange(5) for _ in range(n)]
        for _ in range(1 + j % 24):
            i = rng.randrange(n)
            last = min([n - 1, i + 2] + [u - 1 for u in g if u > i])
            s[i] += 1
            e[rng.randint(i, last)] += 1
        cases.append(dict(s=s, e=e, c=c, g=g, k=rng.randrange(n + 1), w=rng.randrange(sum(c) + 1)))
    tables = budgets = comparisons = 0
    for i, case in enumerate(cases):
        n, c = len(case['s']), case['c']
        if i < len(presets):
            limits = list(itertools.product(range(n + 1), range(sum(c) + 1)))
        else:
            limits = [(case['k'], case['w']), (n, sum(c))]
        laws = integer_tables(case)
        assert laws
        tables += len(laws)
        observed = page.evaluate("""([inst, limits])=>{
          const m = construct(inst);
          return {laws:m.laws.map(law=>law.map(edge=>edge.slice(0,3))),
            states:limits.map(([k,w])=>{
              const s=solve(m,k,w);
              return {leaders:s.leaders.map(a=>a.m), optimal:s.best.m,
                floor:s.floor.m, middle:s.middle.m, opts:s.feasible,
                feasible:s.byMask.filter(Boolean).map(a=>[a.m,a.base,a.top,a.regret,a.worst])};
            })};
        }""", [case, limits])
        got = [tuple(map(tuple, law)) for law in observed['laws']]
        assert set(got) == set(laws) and len(got) == len(laws)
        sets = [{i for i in range(n) if (m >> i) & 1} for m in range(1 << n)]
        costs = [sum(c[i] for i in subset) for subset in sets]
        scores = [[sum(value for a, b, value in law if set(range(a, b + 1)) <= subset)
                   for law in got] for subset in sets]
        for (k, w), state in zip(limits, observed['states'], strict=True):
            budgets += 1
            eligible = {m for m, subset in enumerate(sets) if costs[m] <= w and len(subset) <= k}
            assert state['opts'] == len(eligible)
            assert eligible == {r[0] for r in state['feasible']}
            optimal = [max(scores[m][j] for m in eligible) for j in range(len(laws))]
            for j, leader in enumerate(state['leaders']):
                assert leader in eligible and scores[leader][j] == optimal[j]
            regrets = {}
            for m, minimum, maximum, regret, witness in state['feasible']:
                comparisons += 1
                assert (minimum, maximum) == (min(scores[m]), max(scores[m]))
                losses = [hi - value for hi, value in zip(optimal, scores[m])]
                assert losses[witness] == regret == max(losses)
                regrets[m] = regret
            assert regrets[state['optimal']] == min(regrets.values())
            assert min(scores[state['floor']]) == max(min(scores[m]) for m in eligible)

            def midpoint_twice(m):
                return min(scores[m]) + max(scores[m])

            assert midpoint_twice(state['middle']) == max(map(midpoint_twice, eligible))
            assert regrets[state['middle']] <= 2 * min(regrets.values())
            if api:
                record = dict(start_mass=case['s'], end_mass=case['e'], costs=c,
                              break_after=case['g'], max_items=k, max_cost=w,
                              compare_selection=[p + 1 for p in sorted(sets[state['optimal']])])
                answer = recommend(record)
                m = sum(1 << (position - 1) for position in answer['selected'])
                assert answer['minimax_proved'] and m in eligible
                assert answer['worst_regret'] == regrets[m] == min(regrets.values())
                assert answer['comparison']['other_worst_regret'] == regrets[state['optimal']]
                assert answer['score_range'] == [min(scores[m]), max(scores[m])]
                witness = answer['worst_case']
                entries = witness['compatible_intervals']
                p = tuple(sorted((a['first'] - 1, a['last'] - 1, a['mass']) for a in entries))
                j = got.index(p)
                assert witness['selected_score'] == scores[m][j]
                assert witness['rival_score'] == optimal[j] == scores[m][j] + regrets[m]
    print(f'PASS independent enumeration: {len(cases)} inputs, {tables} integer tables, '
          f'{budgets} budgets, {comparisons} feasible choices')
    if api:
        print(f'PASS native select_evidence.py exact values, ranges and witnesses for {budgets} budgets')


def check_views(page, data):
    checks = 0
    for scope, d in data.items():
        page.locator(f'[data-scope="{scope}"]').press('Enter')
        assert page.locator('[data-scope][aria-pressed=true]').count() == 1
        assert page.locator('[data-scope][aria-pressed=true]').get_attribute('data-scope') == scope
        for budget in ('limited', 'ten'):
            page.select_option('#budget', budget)
            for mode, r in d[budget].items():
                page.select_option('#contrast', mode)
                display = page.evaluate("""()=>{
                  const v={};
                  for(const id of ['aCount','bCount','won','lost','net','gain','aRate','bRate',
                                   'sample','words','interval','resampling']) v[id]=$(id).textContent;
                  for(const id of ['report','raw','audit'])
                    if(!$(id).hidden) v[id]=$(id).getAttribute('href');
                  return v;
                }""")
                for x, source_name in [('aCount', 'a'), ('bCount', 'b'), ('won', 'win'), ('lost', 'loss')]:
                    assert int(display[x].split()[0].replace(',', '')) == r[source_name]
                assert int(display['net'].replace('−', '-')) == r['b'] - r['a']
                assert f"{d['n']:,}" in display['sample']
                assert f"{d['dialogs']:,}" in display['sample']
                assert all(f'{num:.2f}' in display['words'] for num in r['words'])
                for field, expected in [('gain', r['b'] - r['a']), ('aRate', r['a']), ('bRate', r['b'])]:
                    actual = float(display[field].replace('−', '-').strip('%+'))
                    assert abs(actual - 100 * expected / d['n']) <= .005001
                for field, key in [('interval', 'ci'), ('resampling', 'doc')]:
                    if key in r:
                        assert all(f'{num:.2f}' in display[field].replace('−', '-') for num in r[key])
                for x in ('report', 'raw', 'audit'):
                    if x in display:
                        assert (ROOT / display[x]).is_file()
                assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
                assert page.evaluate("""[...document.querySelectorAll('dd,.hit,.toolbar label,.tabs button')]
                                    .every(a=>a.clientWidth>=a.scrollWidth-1)""")
                checks += 1
    return checks


def check_in_scit(page, width, reports):
    fresh = reports['inscit']
    page.locator('[data-scope="pooled"]').press('Enter')
    page.select_option('#budget', 'ten')
    page.select_option('#contrast', 'greedy')
    page.locator('#openNegative').press('Enter')
    assert page.input_value('#contrast') == 'semantic'
    assert page.input_value('#budget') == 'limited'
    assert page.locator('#inscitTrace').is_visible()
    assert '主检验未通过' in page.locator('#takeaway').inner_text()
    assert '主比较' in page.locator('#corpus').inner_text()
    assert not page.locator('#allMethods').get_attribute('open')
    page.locator('#measure').screenshot(path=SCRATCH / f'inscit-{width}.png')
    page.locator('#allMethods summary').press('Enter')
    for plan in ('limited', 'ten'):
        page.select_option('#budget', plan)
        view = fresh['catalog'][plan]
        stages = [int(v.split()[0]) for v in page.locator('#traceParts dd').all_inner_texts()]
        assert stages == view['stages']
        bars = page.locator('#traceBar i').evaluate_all('els=>els.map(e=>parseFloat(e.style.width))')
        assert all(abs(100 * count / 399 - pct) < .0001 for count, pct in zip(stages, bars, strict=True))
        table = page.locator('#methodRows tr').evaluate_all("""rows=>Object.fromEntries(rows.map(r=>
                   [r.dataset.model,[+r.cells[1].textContent,+r.cells[2].textContent]]))""")
        assert table == {s: [v, view['extended'][s]] for s, v in view['fixed'].items()}
        assert all(f'{num:.2f}' in page.locator('#extraText').inner_text() for num in view['auxCI'])
        if plan == 'ten':
            assert '辅助比较' in page.locator('#corpus').inner_text()
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
    page.locator('#allMethods summary').press('Enter')
    page.locator('[data-scope="inscit"]').press('Enter')
    assert page.input_value('#budget') == 'limited'


def check_mixes(page, width):
    expected = reference_points()
    page.locator('#mixMethod summary').press('Enter')
    assert page.locator('#mixProof').is_visible()
    for h in (4, 5, 6):
        page.locator(f'[data-width="{h}"]').press('Enter')
        assert page.locator('[data-width][aria-pressed=true]').count() == 1
        assert page.locator('[data-width][aria-pressed=true]').get_attribute('data-width') == str(h)
        page.locator('#mixValue').press('Home')
        observed = page.evaluate("""()=>{
          const states=[];
          for(let i=0;i<=100;++i){
            $('mixValue').value=i;
            $('mixValue').dispatchEvent(new Event('input'));
            const p=[...document.querySelectorAll('#mixRows .fraction')].map(a=>a.textContent);
            const point=mixPoint(game,i);
            const fixed=rational(point.sameY,point.den);
            if(!$('mixCounter').textContent.includes(fixed+' 的期望分差')) throw Error('wrong fixed rival');
            if($('mixPercent').textContent !== i+'%') throw Error('wrong mixture input');
            if(i===0 && ($('trueStart').textContent!==$('trueNow').textContent ||
                $('pairStart').textContent!==$('pairNow').textContent)) throw Error('wrong left endpoint');
            if(i===100 && ($('trueEnd').textContent!==$('trueNow').textContent ||
                $('pairEnd').textContent!==$('pairNow').textContent)) throw Error('wrong right endpoint');
            if(document.documentElement.scrollWidth>innerWidth ||
               ![...document.querySelectorAll('#mixRows .fraction, .mix-loss td')]
                    .every(e=>e.scrollWidth<=e.clientWidth+1)) throw Error('layout overflow '+i);
            states.push([p,$('trueNow').textContent,$('pairNow').textContent,fixed]);
          }
          return states;
        }""")
        assert observed == expected[h]
        page.locator('#toReal').press('Enter')
        assert page.input_value('#mixValue') == '0'
        page.locator('#mixValue').press('ArrowRight')
        assert page.locator('#trueNow').inner_text() == expected[h][1][1]
        page.locator('#mixValue').press('End')
        assert page.locator('#trueNow').inner_text() == expected[h][-1][1]
        page.locator('#mixValue').press('Home')
        page.locator('#toPair').press('Enter')
        assert page.input_value('#mixValue') == '100'
        page.locator('#mix').screenshot(path=SCRATCH / f'mixed{h}-{width}.png')
    page.locator('#mixMethod summary').press('Enter')
    page.locator('#toReal').press('Enter')


def check_interaction(page, width):
    text = lambda sel: page.locator('#' + sel).inner_text()
    value = lambda sel: int(text(sel))
    assert (value('regret'), value('optimum')) == (2, 1)
    page.locator('#method summary').press('Enter')
    assert page.locator('#design').is_visible()
    page.locator('#method summary').press('Enter')
    page.locator('#theory summary').press('Enter')
    assert page.locator('#theory p').first.is_visible()
    page.locator('#theory summary').press('Enter')
    page.locator('#law').press('Home')
    assert not page.locator('#worst').is_disabled()
    assert value('otherScore') - value('myScore') < value('regret')
    page.click('#worst')
    assert value('otherScore') - value('myScore') == value('regret')
    for idx in range(4):
        page.select_option('#case', str(idx))
        if idx == 3:
            page.locator('#choose').screenshot(path=SCRATCH / f'eight-{width}.png')
        n = page.locator('.cell').count()
        assert n == (3, 4, 6, 8)[idx]
        for action in ('clear', 'best', 'floor', 'middle', 'reset'):
            page.locator('#' + action).press('Enter')
            if action == 'clear':
                assert page.locator('.cell[aria-pressed=true]').count() == 0
            if action == 'best':
                assert value('regret') == value('optimum')
            if action == 'middle':
                assert value('regret') <= 2 * value('optimum')
            assert value('otherScore') - value('myScore') == value('regret')
            assert sum(map(int, page.locator('#witness td:nth-child(2)').all_inner_texts())) == value('mass')
            assert page.locator('#invalid').is_hidden()
        page.locator('#items').press('Home')
        assert page.locator('#invalid').is_visible()
        assert 'compare_selection' not in page.evaluate('JSON.parse(decodeURIComponent($("save").href.split(",")[1]))')
        page.click('#best')
        assert (value('regret'), value('optimum'), value('otherScore')) == (0, 0, 0)
        page.locator('#items').press('End')
        page.locator('#cost').press('End')
        for i in range(n):
            page.locator('.cell').nth(i).press('Space')
        assert page.locator('.cell[aria-pressed=true]').count() == n
        assert value('myScore') == value('mass') and value('regret') == 0
        page.locator('#cost').press('Home')
        assert page.locator('#invalid').is_visible()
        page.click('#reset')
        assert page.locator('#invalid').is_hidden()
        for sel in ['#items', '#cost', '#law']:
            page.locator(sel).press('ArrowLeft')
            page.locator(sel).press('ArrowRight')
        page.click('#reset')
    page.select_option('#case', '0')
    page.locator('.cell').nth(1).press('Space')
    assert value('regret') == 1 and page.locator('.cell[aria-pressed=true]').count() == 1
    page.click('#edit')
    page.fill('#start', '0,0,0')
    page.click('#cancel')
    assert page.locator('#editBox').is_hidden()
    page.click('#edit')
    assert page.input_value('#start') == '4, 3, 0'
    for id, invalid in [('start', '-1,0,1'), ('end', '0,0,0'), ('costs', '1,100,0'),
                        ('end', '6,1,0'), ('gaps', '1,1'), ('gaps', '1'), ('start', '1,1')]:
        old = page.input_value('#' + id)
        page.fill('#' + id, invalid)
        page.click('#editBox .primary')
        assert text('editError') and page.locator('#editBox').is_visible(), (id, invalid)
        page.fill('#' + id, old)
    for id, values in [('start', '2, 2, 1, 0, 1'), ('end', '0，3，2，0，1'),
                       ('costs', '0 1 2 3 4'), ('gaps', '3')]:
        page.fill('#' + id, values)
    page.click('#editBox .primary')
    assert page.input_value('#case') == 'custom' and page.locator('.cell').count() == 5
    page.click('#best')
    with page.expect_download() as result:
        page.click('#save')
    path = SCRATCH / f'input-{width}.json'
    result.value.save_as(path)
    record = json.loads(path.read_bytes())
    assert record['start_mass'] == [2, 2, 1, 0, 1] and record['end_mass'] == [0, 3, 2, 0, 1]
    assert record['costs'] == [0, 1, 2, 3, 4] and record['break_after'] == [3]
    assert record['max_items'] == 1 and record['max_cost'] == 1
    assert record['compare_selection'] == page.evaluate('positions(picked,model.n)')
    page.select_option('#case', '1')
    page.select_option('#case', 'custom')
    assert page.locator('.cell').count() == 5
    page.click('#edit')
    for id, values in [('start', '1 0 0'), ('end', '1 0 0'), ('costs', '0 0 0'), ('gaps', '')]:
        page.fill('#' + id, values)
    page.click('#editBox .primary')
    assert page.locator('#law').is_disabled() and page.locator('#cost').is_disabled()
    assert value('regret') == 1
    page.click('#best')
    assert value('regret') == 0
    assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')


def inspect_repair_solver(page):
    """All 3-state sentence configurations, checked against the sparse solver."""
    import random
    worker = runpy.run_path(str(ROOT / 'passage/preserve.py'))['repair']
    examples = repair_material()['examples']
    assert examples == page.evaluate('repairData.examples')
    states = 0
    for base in examples:
        original = base['paragraphs']
        size = sum(len(p['words']) for p in original)
        total = 3 ** size
        keys = [p['id'] for p in original]
        raw = page.evaluate("""base=>{
          const result=[], n=base.paragraphs.reduce((s,p)=>s+p.words.length,0);
          const encode=names=>base.paragraphs.reduce((mask,r,i)=>names.includes(r.id)?mask|bit(i):mask,0);
          for(let code=0;code<3**n;++code) {
            let rest=code;
            const paragraphs=base.paragraphs.map(row=>{
              const selected=[],candidate=[];
              row.words.forEach((_,j)=>{
                const digit=rest%3;
                rest=Math.floor(rest/3);
                if(digit>=1) candidate.push(j+1);
                if(digit===2) selected.push(j+1);
              });
              return {...row,candidate,selected};
            });
            const r=strictRepair({paragraphs});
            result.push([encode(r.chosen),encode(r.protected),encode(r.added),r.previous_sentences,
                         r.previous_words,r.selected_sentences,r.selected_words,r.utility]);
          }
          return JSON.stringify(result);
        }""", base)
        observed = json.loads(raw)
        assert len(observed) == total
        for code, stats in enumerate(observed):
            digits = sentence_states_from_code(code, size)
            record = []
            for row in original:
                sentence_states = [next(digits) for _ in row['words']]
                record.append(dict(row, candidate=[i+1 for i, v in enumerate(sentence_states) if v],
                                   selected=[i+1 for i, v in enumerate(sentence_states) if v == 2]))
            r = worker({'paragraphs': record})
            encoded = [sum(1 << keys.index(name) for name in r[key])
                       for key in ('chosen', 'protected', 'added')]
            exact = encoded + [r[key] for key in ('previous_sentences', 'previous_words',
                                                   'selected_sentences', 'selected_words', 'utility')]
            assert stats == exact, (code, record, stats, exact)
        states += total
    rng = random.Random(20261216)
    trials = []
    for j in range(128):
        rows = []
        for i in range(1 + j % 7):
            words = [rng.randrange(10) for _ in range(rng.randint(1, 4))]
            pool = [k+1 for k in range(len(words)) if rng.random() < .8]
            pick = [k for k in pool if rng.random() < .5]
            rows.append(dict(id='p' + str(i+1), words=words, candidate=pool,
                             selected=pick, score=rng.choice([0, 1, 3, 7, 9999])))
        trials.append(dict(paragraphs=rows))
    assert [worker(t) for t in trials] == page.evaluate('cases=>cases.map(strictRepair)', trials)
    print(f'PASS strict paragraph repair vs preserve.py: {states} legal preset configurations, '
          f'{len(trials)} random records including ties and zero costs')


def sentence_states_from_code(code, size):
    """Each ternary digit denotes outside the pool, available, or selected."""
    for _ in range(size):
        code, digit = divmod(code, 3)
        yield digit


def check_repair(page, width):
    worker = runpy.run_path(str(ROOT / 'passage/preserve.py'))['repair']
    info = repair_material()

    def assert_current(expected=None):
        rec = page.evaluate('repairRecord')
        if expected is not None:
            assert rec == expected
        native = worker(rec)
        assert native == page.evaluate('strictRepair(repairRecord)')
        assert page.locator('#repairError').is_hidden()
        assert page.locator('#repairOutcome').is_visible()
        assert page.evaluate('JSON.parse(decodeURIComponent($("repairSave").href.split(",")[1]))') == rec
        values = [int(text) for text in page.locator('.repair-metrics tbody td').all_inner_texts()]
        assert values == [native['previous_sentences'], native['selected_sentences'],
                          native['previous_words'], native['selected_words'],
                          len(native['protected']), len(native['chosen'])]
        flags = page.locator('#repairChoice').get_attribute('data-empty')
        assert flags == ('false' if native['chosen'] else 'true')
        assert all(name in page.locator('#repairKept').inner_text() for name in native['protected'])
        assert all(name in page.locator('#repairAdded').inner_text() for name in native['added'])
        assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
        return native

    def export(label):
        with page.expect_download() as result:
            page.locator('#repairSave').press('Enter')
        destination = SCRATCH / f'paragraph-{label}-{width}.json'
        result.value.save_as(destination)
        record = json.loads(destination.read_bytes())
        assert record == page.evaluate('repairRecord')
        assert worker(record) == page.evaluate('strictRepair(repairRecord)')

    def piece(i, j):
        return page.locator(f'.repair-bit[data-row="{i-1}"][data-pos="{j}"]')

    page.locator('header a[href="#repair"]').press('Enter')
    assert_current(info['examples'][0])
    page.locator('#repair').screenshot(path=SCRATCH / f'paragraph-{width}.png')
    export('base')
    score = page.locator('.repair-utility').nth(2)
    assert piece(2, 3).is_disabled()
    for value in ['', '-2', '1.5', '10000']:
        score.fill(value)
        assert page.locator('#repairError').is_visible()
        assert not page.locator('#repairSave').get_attribute('href')
        assert page.locator('#repairOutcome').is_hidden()
    score.fill('22')
    assert assert_current()['added'] == ['guide-3']
    piece(3, 2).press('Space')
    assert assert_current()['protected'] == ['guide-1', 'guide-3']
    page.locator('[data-which="candidate"]').press('Enter')
    assert piece(1, 1).is_disabled() and not piece(2, 3).is_disabled()
    piece(2, 3).press('Space')
    assert page.evaluate('repairRecord.paragraphs[1].candidate') == [1, 2, 3]
    piece(4, 2).click()
    assert page.evaluate('repairRecord.paragraphs[3].candidate') == [1]
    assert_current()
    export('custom')
    page.locator('#repairReset').press('Enter')
    assert_current(info['examples'][0])
    page.locator('[data-repair="1"]').press('Enter')
    assert assert_current(info['examples'][1])['chosen'] == ['note-1', 'note-2']
    page.locator('[data-which="candidate"]').press('Enter')
    piece(4, 2).press('Enter')
    assert assert_current()['chosen'] == ['note-1', 'note-4']
    page.locator('[data-repair="2"]').press('Enter')
    assert assert_current(info['examples'][2])['chosen'] == []
    page.locator('#repairMore summary').press('Enter')
    page.locator('#repair').screenshot(path=SCRATCH / f'paragraph-empty-{width}.png')
    page.locator('[data-which="candidate"]').press('Enter')
    piece(3, 2).press('Enter')
    assert assert_current()['chosen'] == ['clip-3']
    page.locator('[data-which="selected"]').press('Enter')
    piece(1, 1).press('Enter')
    piece(2, 2).press('Enter')
    assert assert_current()['previous_sentences'] == 0
    trial = info['trial']
    assert page.locator('#trialTitle').inner_text().startswith('1,168 轮 · 249 个对话')
    assert page.locator('#trialHits').inner_text().startswith('42 → 71')
    assert '29 轮，丢失 0 轮' in page.locator('#trialDelta').inner_text()
    assert '3 胜 1 负' in page.locator('#trialDirect').inner_text()
    assert '895 轮' in page.locator('#trialCaveat').inner_text()
    for i, name in enumerate(('F', 'keep.strict', 'direct')):
        output = page.locator('#trialRows tr').nth(i).locator('td').all_inner_texts()[1:]
        method = trial['methods'][name]
        assert output == [str(method['hits']), f"{method['avg_sentences']:.2f}", f"{method['avg_words']:.2f}"]
    for i, row in enumerate(info['dev']):
        output = page.locator(f'#repairDev td:nth-child({i+2})').all_inner_texts()
        assert output[0] == f"{row['before']} → {row['after']}"
        assert output[1] == f"{row['pair']['win']} / {row['pair']['loss']}"
        for index, key in ((2, 'sentences'), (3, 'words')):
            assert output[index] == ' → '.join(f"{n/row['n']:.2f}" for n in row[key])
        assert output[4] == '1 轮'
        assert output[5] == f"+{row['pair']['pp']:.2f}"
        assert output[6] == ' 至 '.join(f'{x:.2f}' for x in row['pair']['ci_dialog'])
    page.locator('#repairMore summary').press('Enter')
    page.locator('[data-repair="0"]').press('Enter')


def check_extensions(page, width):
    studies = extra_studies()

    def value(key):
        return page.locator('#' + key).inner_text()

    def aligned():
        assert page.evaluate("""document.documentElement.scrollWidth <= innerWidth &&
            [...document.querySelectorAll('.study[open] :is(th,td,button,summary,select,p,h3,.effect,.small)')]
                .every(e=>e.scrollWidth<=e.clientWidth+1)""")

    def decimal(x):
        return f'{x:.3f}'.replace('-', '−')

    def span(ci):
        return ' 至 '.join(map(decimal, ci))

    assert not page.locator('#reader').evaluate('e=>e.open')
    page.locator('a[href="#reader"]').press('Enter')
    assert page.locator('#reader').evaluate('e=>e.open')
    assert value('readerDigest') == 'F1 主比较 · QuAC +0.881 · CoQA +2.138'
    for scope, d in studies['reader'].items():
        page.locator(f'[data-reader="{scope}"]').press('Space')
        assert page.locator('[data-reader][aria-pressed="true"]').get_attribute('data-reader') == scope
        assert f'{d["n"]:,} 轮 · {d["dialogs"]} 个对话' in value('readerTitle')
        for k, m in d['models'].items():
            row = page.locator('#readerRows tr').filter(has_text=re.compile(r'^' + re.escape(k) + ' '))
            assert row.locator('td').all_inner_texts() == [decimal(m['F1']), decimal(m['EM'])+'%', str(m['EM_count'])]
        for base, pair in d['contrasts'].items():
            page.select_option('#readerBase', base)
            assert value('readerLabel').startswith('X.D − ' + base)
            assert page.locator('#readerRows .base th').inner_text().startswith(base+' ')
            assert page.locator('#readerRows .main th').inner_text().startswith('X.D ')
            for name, m in pair.items():
                key = 'reader' + name
                assert value(key) == ('+' if m['delta'] > 0 else '') + decimal(m['delta']) + (
                    ' 分' if name == 'F1' else ' 个百分点')
                ci = m['ci']
                label = '调整后 97.5%' if name == 'F1' and base == 'O.D' else '95%'
                assert value(key + 'CI') == label+' 区间 '+span(ci)+('，含零' if ci[0] <= 0 <= ci[1] else '')
            f = pair['F1']
            assert value('readerWins') == (
                f'按轮比较 F1，X.D 较高 {f["win"]:,} 轮，较低 {f["loss"]:,} 轮，同分 {f["tie"]:,} 轮。')
            aligned()
            if (scope, base) in [('quac', 'O.D'), ('coqa', 'X.I')]:
                page.locator('#reader').screenshot(path=SCRATCH / f'reader-{scope}-{width}.png')
    page.locator('#readerBase').press('Home')
    assert page.locator('#readerBase').input_value() == 'O.D' and 'F1 主比较' in value('readerLabel')
    page.locator('#reader summary').press('Enter')
    assert not page.locator('#reader').evaluate('e=>e.open')

    page.locator('a[href="#rolling"]').press('Enter')
    assert page.locator('#rolling').evaluate('e=>e.open')
    assert page.locator('#rollingRows td:last-child').all_inner_texts() == ['42', '71', '126', '80', '133']
    assert '133 轮，丢失原 F 的 9 轮' in value('rollingLimit')
    assert '−0.343 至 1.557' in value('rollingLimit')
    roll = studies['rolling']
    for mode, baseline in [('carry', 'fixed'), ('direct0', 'originalF'), ('union', 'fixed')]:
        page.locator(f'[data-roll="{mode}"]').press('Enter')
        assert page.locator('[data-roll][aria-pressed="true"]').get_attribute('data-roll') == mode
        prev, now = (roll['hits'][k] for k in (baseline, mode))
        assert value('rollingScore') == f'{prev} → {now} 轮'
        assert page.locator('#rollingRows .base td:last-child').inner_text() == str(prev)
        assert page.locator('#rollingRows .main td:last-child').inner_text() == str(now)
        p = roll['pairs'][mode]
        assert value('rollingDelta') == f'新增 {p["win"]} 轮，丢失 {p["loss"]} 轮，净增 {p["net"]} 轮。'
        assert value('rollingCI') == f'变化 +{decimal(p["pp"])} 个百分点，95% 区间 {span(p["ci_dialog"])}。'
        assert {'union':'42 轮命中全部保留', 'carry':'理论上限也只有 81 轮',
                'direct0':'新增 20 轮、丢失 13 轮'}[mode] in value('rollingTrade')
        aligned()
        page.locator('#rolling').screenshot(path=SCRATCH / f'rolling-{mode}-{width}.png')
    page.locator('#rolling summary').press('Space')
    assert not page.locator('#rolling').evaluate('e=>e.open')
    page.locator('a[href="#rolling"]').press('Enter')
    assert page.locator('#rolling').evaluate('e=>e.open')
    page.locator('#rolling summary').press('Enter')


def check_browser(data, args):
    if args.playwright_path:
        sys.path.insert(0, str(args.playwright_path.resolve()))
    from playwright.sync_api import sync_playwright

    chrome = Path(r'C:\Program Files\Google\Chrome\Application\chrome.exe')
    binary = str(args.chrome) if args.chrome else str(chrome) if chrome.is_file() else None
    SCRATCH.mkdir(parents=True, exist_ok=True)
    with sync_playwright() as pw:
        browser = pw.chromium.launch(headless=True, executable_path=binary)
        try:
            for width, height in [(1190, 1000), (790, 910), (390, 850), (320, 800)]:
                page = browser.new_page(viewport=dict(width=width, height=height), offline=True,
                                        has_touch=width <= 790, color_scheme='light')
                errors = []
                page.on('pageerror', lambda e: errors.append(str(e)))
                page.on('request', lambda r: errors.append(r.url) if not r.url.startswith('file:') else None)
                page.on('console', lambda m: errors.append(m.text) if m.type == 'error' else None)
                page.set_default_timeout(7000)
                page.goto(PAGE.as_uri())
                page.screenshot(path=SCRATCH / f'overview-{width}.png', full_page=True)
                if width == 1190:
                    inspect_solver(page, args.api)
                    inspect_repair_solver(page)
                views = check_views(page, data)
                assert views == 72
                check_in_scit(page, width, data)
                check_mixes(page, width)
                assert not any(s in page.locator('body').inner_text() for s in ['NaN', 'undefined', '[object Object]'])
                check_interaction(page, width)
                check_repair(page, width)
                check_extensions(page, width)
                page.emulate_media(color_scheme='dark')
                page.select_option('#case', '2')
                page.screenshot(path=SCRATCH / f'dark-{width}.png', full_page=True)
                for name in ('reader', 'rolling'):
                    page.goto(PAGE.as_uri() + '#' + name)
                    page.reload()
                    assert page.locator('#' + name).evaluate('e=>e.open')
                    page.locator('#' + name).screenshot(path=SCRATCH / f'dark-{name}-{width}.png')
                assert not errors, errors
                print(f'PASS {width}px: {views} paired report views, 16 InSCIt systems, '
                      '303 width mixtures, strict paragraph repair, 6 reader and 3 rolling views, example controls, '
                      'keyboard, invalid inputs, custom JSON export, offline')
                page.close()
        finally:
            browser.close()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--browser', action='store_true', help='also exercise the UI and solver in local Chrome')
    parser.add_argument('--api', action='store_true', help='compare browser and native Python endpoint decisions')
    parser.add_argument('--chrome', type=Path, help='path to a local Chrome or Chromium executable')
    parser.add_argument('--playwright-path', type=Path, help='optional directory containing Playwright for Python')
    options = parser.parse_args()
    if options.api and not options.browser:
        parser.error('--api requires --browser')
    reports = summaries()
    check_files(PAGE.read_text(encoding='utf-8'), reports)
    if options.browser:
        check_browser(reports, options)
