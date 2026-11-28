#!/usr/bin/env python3
"""Independent exhaustive maximizer audit for the proposed second interval.

Run: python3 check_band.py --max-k 8
Every subset is visited. A subset is skipped only when its cardinality is
strictly below that of an AP-free subset already observed. No claimed value
of r_k(N), restriction to two holes, or bound d <= 2 is used by the optimizer.
The exact arithmetic-progression masks are generated directly in [1,N].
"""
from __future__ import annotations

import argparse
import itertools
import json
from pathlib import Path
import time


def progressions(k: int, n: int) -> list[int]:
    assert k >= 2
    return [sum(1 << (a + i * d - 1) for i in range(k))
            for a in range(1, n + 1)
            for d in range(1, n + 1)
            if a + (k - 1) * d <= n]


def maximize(k: int, n: int) -> tuple[int, set[int], int, list[int]]:
    aps = progressions(k, n)
    best = -1
    extremizers: set[int] = set()
    tested = 0
    for mask in range(1 << n):
        size = mask.bit_count()
        if size < best:
            continue
        tested += 1
        if all(mask & ap != ap for ap in aps):
            if size > best:
                best, extremizers = size, set()
            extremizers.add(mask)
    return best, extremizers, tested, aps


def criterion(k: int, n: int, x: int, y: int) -> bool:
    return (x < y and n - 2 * k + 1 <= x <= k
            and n - k + 1 <= y <= 2 * k
            and y - x <= k and x % 2 != y % 2)


def omitted(mask: int, n: int) -> list[int]:
    return [x for x in range(1, n + 1) if not mask & (1 << (x - 1))]


def inspect(k: int, n: int, assert_band: bool) -> dict:
    best, actual, tested, aps = maximize(k, n)
    full = (1 << n) - 1
    predicted = {full ^ (1 << (x - 1)) ^ (1 << (y - 1))
                 for x, y in itertools.combinations(range(1, n + 1), 2)
                 if criterion(k, n, x, y)}
    pair_failures = []
    for x, y in itertools.combinations(range(1, n + 1), 2):
        mask = full ^ (1 << (x - 1)) ^ (1 << (y - 1))
        free = all(mask & ap != ap for ap in aps)
        if free != criterion(k, n, x, y):
            pair_failures.append([x, y])
    result = {
        'k': k, 'N': n, 'r_exact': best, 'claimed_r': n - 2,
        'subsets_visited': 1 << n, 'subsets_tested_for_APs': tested,
        'progression_count': len(aps), 'maximizer_count': len(actual),
        'predicted_count': len(predicted),
        'classification_exact': actual == predicted,
        'two_hole_criterion_exact': not pair_failures,
        'unpredicted_maximizers_holes': [omitted(m, n) for m in sorted(actual - predicted)][:8],
        'predicted_nonmaximizers_holes': [omitted(m, n) for m in sorted(predicted - actual)][:8],
        'pair_criterion_failures': pair_failures[:8],
    }
    if assert_band:
        assert 3 <= k and 2 * k <= n <= 3 * k - 3
        assert best == n - 2, result
        assert actual == predicted and not pair_failures, result
        x, y = (k, 2 * k) if k % 2 else (k - 1, 2 * k - 2)
        assert criterion(k, n, x, y), (k, n, x, y)
        assert full ^ (1 << (x - 1)) ^ (1 << (y - 1)) in actual
        result['uniform_witness_holes'] = [x, y]
        result['all_maximizer_holes'] = [omitted(m, n) for m in sorted(actual)]
    return result


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument('--max-k', type=int, default=8)
    p.add_argument('--output', type=Path, default=Path(__file__).with_name('results.json'))
    args = p.parse_args()
    started = time.monotonic()
    cases = [inspect(k, n, True)
             for k in range(3, args.max_k + 1)
             for n in range(2 * k, 3 * k - 2)]
    boundaries = [inspect(k, n, False) for k, n in [(3, 5), (3, 7), (4, 7), (6, 16)]]
    report = {'max_k': args.max_k, 'band_case_count': len(cases),
              'band_subsets_visited': sum(c['subsets_visited'] for c in cases),
              'band_subsets_tested_for_APs': sum(c['subsets_tested_for_APs'] for c in cases),
              'all_band_checks_passed': True,
              'elapsed_seconds': round(time.monotonic() - started, 3),
              'cases': cases, 'outside_band_examples': boundaries}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ['cases', 'outside_band_examples']}, indent=2))
    print('Output:', args.output)


if __name__ == '__main__':
    main()
