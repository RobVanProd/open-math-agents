"""Small independent checks of the proposed second-band extremizer criterion.

This is a diagnostic of a mathematical proof, not a Lean certificate.
Run with Python 3; writes the adjacent JSON result.
"""
import itertools
import json
from pathlib import Path


def progressions(k, n):
    return [
        frozenset(a + i * d for i in range(k))
        for d in range(1, (n - 1) // (k - 1) + 1)
        for a in range(1, n - (k - 1) * d + 1)
    ]


def criterion(k, n, x, y):
    return (n - 2 * k + 1 <= x <= k
            and n - k + 1 <= y <= 2 * k
            and y - x <= k and (y - x) % 2 == 1)


pair_cases = interval_cases = full_set_cases = 0
examples = []
for k in range(3, 16):
    for n in range(2 * k, 3 * k - 2):
        aps = progressions(k, n)
        valid_pairs = []
        for x, y in itertools.combinations(range(1, n + 1), 2):
            actual = all(x in ap or y in ap for ap in aps)
            assert actual == criterion(k, n, x, y), (k, n, x, y)
            pair_cases += 1
            if actual:
                valid_pairs.append((x, y))
        witness = (k, 2 * k) if k % 2 else (k - 1, 2 * k - 2)
        assert witness in valid_pairs
        interval_cases += 1
        if k <= 5:
            maxima = []
            best = 0
            for mask in range(1 << n):
                subset = {i + 1 for i in range(n) if mask >> i & 1}
                full_set_cases += 1
                if all(not ap <= subset for ap in aps):
                    if len(subset) > best:
                        best, maxima = len(subset), [subset]
                    elif len(subset) == best:
                        maxima.append(subset)
            assert best == n - 2
            expected = [set(range(1, n + 1)) - set(p) for p in valid_pairs]
            assert {frozenset(s) for s in maxima} == {frozenset(s) for s in expected}
            examples.append({"k": k, "N": n, "r": best, "maximizers": len(maxima)})

result = {"status": "all assertions passed", "pair_k_range": [3, 15],
          "intervals_checked": interval_cases, "pair_cases_checked": pair_cases,
          "all_subsets_checked": full_set_cases, "small_examples": examples,
          "qualification": "Diagnostic enumeration only; no Lean check was run."}
Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
