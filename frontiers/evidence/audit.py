"""Structural audit on FEVER and retrieval replay on BEIR FEVER. Python 3.10+."""
import argparse
import hashlib
import json
import math
from collections import Counter, defaultdict

from certificates import find_swap, nested
from evidence_bounds import Margins, Roles, hit, minimal
from sources import HERE, SOURCES, group_indices, load_inputs

K_VALUES = (1, 2, 3, 5, 10, 100)


def structural(rows, model, mins, roles):
    u, core = model.universe, roles.required
    least = model.sizes[0]
    # How often is each simple encoding exact for every possible item subset?
    return {
        'queries': 1,
        'input_rows': len(rows),
        'unique_rows': len(set(rows)),
        'minimal_rows': len(mins),
        'qrel_items': len(u),
        'distinct_multi': int(len(set(rows)) > 1),
        'minimal_multi': int(len(mins) > 1),
        'minimal_multi_with_compound': int(len(mins) > 1 and max(map(len, mins)) > 1),
        'minimal_multi_all_compound': int(len(mins) > 1 and least > 1),
        'proper_superset': int(len(set(rows)) > len(mins)),
        'inactive_items': len(u - core - roles.optional),
        'has_inactive_item': int(bool(u - core - roles.optional)),
        'ambiguity_union': int(len(u) > 1),
        'ambiguity_union_min': int(least < len(u)),
        'ambiguity_margins': int(model.function_ambiguous(rows)),
        'exact_or': int(len(mins) == len(u) and all(len(g) == 1 for g in mins)),
        'exact_all': int(least == len(u)),
        'exact_first_row': int(len(mins) == 1 and rows[0] in mins),
        'exact_shortest_row': int(len(mins) == 1),
        'exact_count_min': int(len(mins) == math.comb(len(u), least)
                               and all(len(g) == least for g in mins)),
        'exact_core_count_min': int(len(mins) == math.comb(len(u-core), least-len(core))
                                    and all(len(g) == least for g in mins)),
        'exact_roles_without_fallback': int(not roles.fallback),
        'explicit_fallback': int(bool(roles.fallback)),
        'fallback_rows': len(roles.fallback)
    }


def analyze_structure(records, split_ids, page):
    counts, budgets = defaultdict(Counter), defaultdict(Counter)
    witnesses = []
    for q, record in records.items():
        index, rows = group_indices(record, page)
        model = Margins.of(rows)
        mins = minimal(rows)
        roles = Roles.encode(rows)
        assert roles.decode() == mins
        summary = structural(rows, model, mins, roles)
        split = 'test' if q in split_ids['test'] else 'dev'
        for cohort in ['all', split] + (['multi'] if summary['distinct_multi'] else []):
            counts[cohort].update(summary)

        # Only the groups of size <=k can contribute. Verify each distinct case
        # once, even when several cutoffs produce the same truncated predicate.
        solved = {}
        for key in (1, 2, 3, 5, 10, 'unlimited'):
            k = len(index) if key == 'unlimited' else min(key, len(index))
            relevant = frozenset(g for g in mins if len(g) <= k)
            if relevant not in solved:
                t = nested(relevant)
                if t is not None:
                    assert t.verify(relevant, len(index)), (q, key)
                    solved[relevant] = ('nested' if relevant else 'always_false', None)
                else:
                    swap = find_swap(rows, relevant)
                    if swap is None:
                        solved[relevant] = ('unresolved', None)
                    else:
                        assert swap.verify(rows, k), (q, key)
                        assert summary['ambiguity_margins']
                        solved[relevant] = ('nonadditive_swap', swap)
            decision, swap = solved[relevant]
            budgets[str(key)][decision] += 1
            budgets[str(key)]['compound_required_feasible'] += int(
                bool(relevant) and model.sizes[0] > 1)
            if swap is not None:
                budgets[str(key)][split + '_nonadditive'] += 1
                budgets[str(key)]['swap_also_singleton'] += int(model.sizes[0] == 1)
                disjoint_pairs = (len(swap.left) == len(swap.right) == 2
                                  and swap.left.isdisjoint(swap.right))
                budgets[str(key)]['swap_disjoint_pairs'] += int(disjoint_pairs)
                budgets[str(key)]['only_two_disjoint_pairs'] += int(
                    disjoint_pairs and len(relevant) == 2)
                if key == 5:
                    # Anonymous membership patterns only. No text, doc ID, or
                    # query ID is retained. A deterministic hash checks replay.
                    witnesses.append([sorted(g) for g in (
                        swap.left, swap.right, swap.new_left, swap.new_right)])
    assert counts['all']['ambiguity_margins'] == counts['multi']['ambiguity_margins']
    for result in budgets.values():
        assert sum(result[s] for s in ('nested', 'always_false', 'nonadditive_swap', 'unresolved')) == len(records)
        for s in ('nested', 'always_false', 'nonadditive_swap', 'unresolved'):
            result.setdefault(s, 0)
    return {
        'counts': dict(counts),
        'threshold_by_budget': dict(budgets),
        'anonymous_swap_patterns_at_5_sha256': hashlib.sha256(
            json.dumps(witnesses, separators=(',', ':')).encode()).hexdigest(),
    }


def audit_ranking(records, qrels, pool):
    hist = defaultdict(lambda: defaultdict(Counter))
    ndcg, recall100 = [], []
    for q, ranked in pool.items():
        index, rows = group_indices(records[q], True)
        model, roles = Margins.of(rows), Roles.encode(rows)
        ranks = [p for p, _ in ranked]
        n = len(index)
        rel = qrels[q]
        ndcg.append(sum(1 / math.log2(i+2) for i, p in enumerate(ranks[:10]) if p in rel)
                    / sum(1 / math.log2(i+2) for i in range(min(10, n))))
        recall100.append(len(rel.intersection(ranks)) / n)
        cohorts = ['all']
        if len(set(rows)) > 1:
            cohorts.append('multi')
        if len(minimal(rows)) > 1:
            cohorts.append('minimal_multi')
        if n > 1:
            cohorts.append('multiple_pages')
        for k in K_VALUES:
            items = frozenset(index[p] for p in ranks[:k] if p in index)
            gold = hit(rows, items)
            assert roles.score(items) == gold
            lo, hi = model.single(items)
            assert lo <= gold <= hi
            size = model.sizes[0]
            assert int(len(items) == n) <= lo <= hi <= int(len(items) >= size)
            preds = {
                'hit_any': bool(items),
                'hit_all': len(items) == n,
                'first_group': rows[0] <= items,
                'one_shortest': min(rows, key=len) <= items,
                'count_min': len(items) >= size,
                'core_count_min': roles.required <= items and len(items) >= size,
                'roles_no_fallback': (roles.required <= items and
                                      (not roles.optional or bool(roles.optional & items)))
            }
            measures = {
                'queries': 1,
                'gold_complete': gold,
                'union_recall_sum': len(items) / n,
                'ambiguous_union': int(0 < len(items) < n),
                'ambiguous_union_min': int(size <= len(items) < n),
                'ambiguous_margins': hi - lo,
                'margins_lower': lo,
                'margins_upper': hi,
                'union_lower': int(n == len(items)),
                'union_upper': int(bool(items)),
                'union_min_lower': int(n == len(items)),
                'union_min_upper': int(len(items) >= size)
            }
            for name, pred in preds.items():
                measures[name + '_fp'] = int(pred and not gold)
                measures[name + '_fn'] = int(gold and not pred)
            for cohort in cohorts:
                hist[cohort][str(k)].update(measures)
    for by_k in hist.values():
        for row in by_k.values():
            assert row['union_upper'] - row['union_lower'] == row['ambiguous_union']
            assert row['union_min_upper'] - row['union_min_lower'] == row['ambiguous_union_min']
            assert row['ambiguous_union'] == row['hit_any_fp'] + row['hit_all_fn']
            assert row['ambiguous_union'] >= row['ambiguous_union_min'] >= row['ambiguous_margins']
            row['mean_binary_recall'] = round(row.pop('union_recall_sum') / row['queries'], 9)
    return {
        'ndcg_10': round(math.fsum(ndcg) / len(pool), 9),
        'recall_100': round(math.fsum(recall100) / len(pool), 9),
        'cohorts_by_k': {key: dict(values) for key, values in hist.items()},
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--cache', action='store_true', help='Persist inputs in the ignored .cache directory')
    parser.add_argument('--offline', action='store_true', help='Require previously cached data')
    args = parser.parse_args()
    records, split_ids, qrels, pool = load_inputs(**vars(args))
    result = {
        'public_sources': {name: dict(url=url, sha256=digest)
                           for name, (url, digest) in SOURCES.items()},
        'verified_join': {'fever_dev_total': 19998, 'excluded_nei': 6666,
                          'exact_qrels_union_matches': len(qrels),
                          'bm25_test_queries': len(pool)},
        'sentence': analyze_structure(records, split_ids, False),
        'page': analyze_structure(records, split_ids, True),
        'ranking': audit_ranking(records, qrels, pool),
    }
    out = HERE / 'summary.json'
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(out)
    print('BM25 nDCG@10:', result['ranking']['ndcg_10'])
    print('BM25 top 10:', result['ranking']['cohorts_by_k']['all']['10'])
    for unit in ['sentence', 'page']:
        print(unit, result[unit]['counts']['all'])
        print(unit, result[unit]['threshold_by_budget']['5'])


if __name__ == '__main__':
    main()
