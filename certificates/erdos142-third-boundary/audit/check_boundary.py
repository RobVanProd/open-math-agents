#!/usr/bin/env python3
"""Exhaustive audit at N=3*k-2; no Lean builds or network access.

The optimizer visits every subset, pruning only those smaller than an
already observed AP-free set. It assumes neither the proposed maximum nor
any classification of the progression differences. Default k=3,...,8 covers
all residue classes modulo six and never enumerates more than 2**22 sets
in any case (fewer than 2**23 across all six cases combined).
"""
from __future__ import annotations
import argparse
import itertools
import json
from pathlib import Path
import time


def aps(k: int, n: int) -> list[int]:
    return [sum(1 << (a + i * d - 1) for i in range(k))
            for a in range(1, n + 1)
            for d in range(1, n + 1)
            if a + (k - 1) * d <= n]


def ap_free(mask: int, progressions: list[int]) -> bool:
    return all(mask & p != p for p in progressions)


def maximize(n: int, progressions: list[int]) -> tuple[int, set[int], int]:
    best, tested = -1, 0
    result: set[int] = set()
    for mask in range(1 << n):
        count = mask.bit_count()
        if count < best:
            continue
        tested += 1
        if ap_free(mask, progressions):
            if count > best:
                best, result = count, set()
            result.add(mask)
    return best, result, tested


def remaining(n: int, holes: tuple[int, ...]) -> int:
    return ((1 << n) - 1) ^ sum(1 << (x - 1) for x in holes)


def holes_of(n: int, mask: int) -> list[int]:
    return [x for x in range(1, n + 1) if not mask & (1 << (x - 1))]


def pair_criterion(k: int, x: int, y: int) -> bool:
    if k % 2:
        shape = (x, y) in [(k - 1, 2 * k - 1), (k, 2 * k)]
    else:
        shape = (x, y) == (k, 2 * k - 1)
    return shape and (x % 3 == 1 or y % 3 == 1)


def triple_criterion(k: int, x: int, y: int, z: int) -> bool:
    gaps = x <= k and y - x <= k and z - y <= k and z >= 2 * k - 1
    odd_count = (x % 2) + (y % 2) + (z % 2)
    if odd_count not in [1, 2]:
        return False
    singleton_parity = 1 if odd_count == 1 else 0
    single = next(v for v in [x, y, z] if v % 2 == singleton_parity)
    return (gaps and k - 1 <= single <= 2 * k
            and any(v % 3 == 1 for v in [x, y, z]))


def triple_conditional_form(k: int, x: int, y: int, z: int) -> bool:
    return (x <= k and y - x <= k and z - y <= k and z >= 2 * k - 1
            and (x % 2 != y % 2 or y % 2 != z % 2)
            and (x % 2 != y % 2 or z <= 2 * k)
            and (y % 2 != z % 2 or x >= k - 1)
            and any(v % 3 == 1 for v in [x, y, z]))


def check(k: int) -> dict:
    n = 3 * k - 2
    progressions = aps(k, n)
    maximum, maximizers, tested = maximize(n, progressions)
    pairs, triples = set(), set()
    for holes in itertools.combinations(range(1, n + 1), 2):
        mask = remaining(n, holes)
        criterion = pair_criterion(k, *holes)
        assert ap_free(mask, progressions) == criterion, ('pair', k, holes)
        if criterion:
            pairs.add(mask)
    for holes in itertools.combinations(range(1, n + 1), 3):
        mask = remaining(n, holes)
        criterion = triple_criterion(k, *holes)
        assert criterion == triple_conditional_form(k, *holes), ('equivalent forms', k, holes)
        assert ap_free(mask, progressions) == criterion, ('triple', k, holes)
        if criterion:
            triples.add(mask)
    two_holes_possible = k % 6 in [1, 4, 5]
    expected = n - (2 if two_holes_possible else 3)
    assert maximum == expected, ('cardinality', k, maximum, expected)
    assert maximizers == (pairs if two_holes_possible else triples), ('maximizers', k)
    witness = ((k - 1, 2 * k - 1) if k % 2 else (k, 2 * k - 1)) if two_holes_possible else (
        (1, k, 2 * k) if k % 2 else (1, k, 2 * k - 1))
    assert remaining(n, witness) in maximizers, ('witness', k, witness)
    return {'k': k, 'N': n, 'k_mod_6': k % 6, 'maximum': maximum,
            'predicted_maximum': expected, 'maximizer_count': len(maximizers),
            'AP_free_two_hole_sets': len(pairs), 'AP_free_three_hole_sets': len(triples),
            'subsets_visited': 1 << n, 'subsets_AP_tested': tested,
            'progression_count': len(progressions), 'uniform_witness_holes': witness,
            'all_maximizer_holes': [holes_of(n, mask) for mask in sorted(maximizers)]}


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument('--max-k', type=int, choices=range(3, 9), default=8)
    p.add_argument('--output', type=Path, default=Path(__file__).with_name('boundary-results.json'))
    args = p.parse_args()
    start = time.monotonic()
    cases = [check(k) for k in range(3, args.max_k + 1)]
    report = {'all_checks_passed': True, 'cases': cases,
              'subsets_visited': sum(x['subsets_visited'] for x in cases),
              'subsets_AP_tested': sum(x['subsets_AP_tested'] for x in cases),
              'largest_power_set': max(x['subsets_visited'] for x in cases),
              'elapsed_seconds': round(time.monotonic() - start, 3)}
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'cases'}, indent=2))
    for c in cases:
        print('k={k}, N={N}, r={maximum}, maximizers={maximizer_count}, pair_sets={AP_free_two_hole_sets}'.format(**c))


if __name__ == '__main__':
    main()
