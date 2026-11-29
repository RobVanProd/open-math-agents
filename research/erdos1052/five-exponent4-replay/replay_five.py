#!/usr/bin/env python3
"""Independent exact-integer replay of desk note 258539, not a Lean proof.

Written from the mathematical search specification and inspected definitions of
aroth01's public core-5^2 Lean search. No downloaded program is executed.
Only Python's standard library is used. All proof inequalities use integers.
The one-sided compositeness test is deliberately NOT a primality oracle.
"""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import prod
from pathlib import Path
import json
import time


SMALL_FACTORS = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)


@lru_cache(maxsize=None)
def composite_certificate(v):
    """Every rejected v has a proper divisor or fails a necessary prime test."""
    if any(v % q == 0 and q < v for q in SMALL_FACTORS):
        return True
    if v < (1 << 64):
        return pow(2, max(v - 1, 0), v) != 1 % v or (
            3 < v and pow(3, v - 1, v) != 1 % v
        )
    return False


def valuation_five(v):
    assert v > 0
    result = 0
    while v % 5 == 0:
        v //= 5
        result += 1
    return result


def open_members(xs, closed):
    return tuple(c for c in xs if c != closed and all((x + 1) % c for x in xs))


def subset_products_at_most(bound, members):
    # The source's empty-list branch includes 1 even for bound = 0.
    values = [1]
    for c in reversed(members):
        values += [c * d for d in values if c * d <= bound]
    return values


def candidates(opens, s, n, total_ledger):
    result = set()
    for j in range(total_ledger + 1):
        five_j = 5 ** j
        if s * five_j % (5 ** (total_ledger + 1)) == 0:
            continue
        for d in subset_products_at_most(n // five_j, opens):
            b = five_j * d
            power = max(1, (n // b).bit_length())
            v = (1 << power) * b - 1
            if v + 1 < 2 * n:
                assert n <= v
                result.add(v)
    return tuple(sorted(result))


def replay(core=625, exponent_floor=128, initial_x=(313, 157, 79),
           initial_y=(19, 5, 2), closed=313, total_ledger=3,
           node_limit=1000000):
    counts = Counter()
    digest = sha256()
    largest_split = 0
    max_depth = 0
    max_window = 0
    max_open = 0
    max_split_state = None
    initial_n = 3
    stack = [(initial_x, initial_y, initial_n, 0)]
    started = time.monotonic()
    while stack:
        xs, ys, n, depth = stack.pop()
        counts['states'] += 1
        if counts['states'] > node_limit:
            raise RuntimeError('Explicit replay node limit reached; no success claimed')
        assert len(set(xs)) == len(xs)
        assert not set(xs).intersection(ys)
        s, d = prod(x + 1 for x in xs), prod(xs)
        o = open_members(xs, closed)
        used = valuation_five(s)
        assert used <= total_ledger
        left = total_ledger - used
        max_depth = max(max_depth, depth)
        max_window = max(max_window, n)
        max_open = max(max_open, len(o))
        digest.update(json.dumps([xs, ys, n, depth], separators=(',', ':')).encode())
        digest.update(b'\n')
        if (core + 1) * s >= 2 * core * d:
            counts['upper_leaves'] += 1
            continue
        k = len(o) + left
        u = (core + 1) * s * (n + 1) ** (k + 1)
        v = 2 * core * d * (n - 1) ** k * max(n - 3, 0)
        if n >= 5 and (v - u) * (1 << exponent_floor) > u:
            counts['lower_leaves'] += 1
            continue
        live = next((p for p in candidates(o, s, n, total_ledger)
                     if p != 0 and p not in xs and p not in ys
                     and not composite_certificate(p)), None)
        if live is None:
            counts['window_advances'] += 1
            stack.append((xs, ys, 2 * n - 1, depth + 1))
        else:
            counts['splits'] += 1
            if live > largest_split:
                largest_split = live
                max_split_state = {'x': xs, 'y': ys, 'n': n, 'depth': depth,
                                   'open': o, 'five_budget_left': left}
            # Stack order follows the Lean search: inclusion then exclusion.
            stack.append((xs, (live,) + ys, n, depth + 1))
            stack.append(((live,) + xs, ys, live, depth + 1))
    assert counts['states'] == 2 * counts['splits'] + counts['window_advances'] + 1
    assert counts['upper_leaves'] + counts['lower_leaves'] == counts['splits'] + 1
    return {
        'counts': dict(counts), 'max_depth_root_zero': max_depth,
        'largest_split_candidate': largest_split, 'max_window': max_window,
        'max_open_members': max_open, 'largest_split_state': max_split_state,
        'state_trace_sha256': digest.hexdigest(),
        'elapsed_seconds': round(time.monotonic() - started, 6),
        'parameters': {'core': core, 'exponent_floor': exponent_floor,
                       'initial_x': initial_x, 'initial_y': initial_y,
                       'closed': closed, 'total_ledger': total_ledger},
        'proof_status': 'Independent Python evidence only; not a Lean kernel proof.',
    }


if __name__ == '__main__':
    result = replay()
    result['expected_from_note_258539'] = {
        'states': 18727, 'splits': 5546, 'window_advances': 7634,
        'upper_leaves': 282, 'lower_leaves': 5265,
        'max_depth_root_zero': 85, 'largest_split_candidate': 8796067856383,
    }
    expected = result['expected_from_note_258539']
    result['all_reported_statistics_match'] = (
        all(result['counts'][k] == expected[k] for k in result['counts'])
        and result['max_depth_root_zero'] == expected['max_depth_root_zero']
        and result['largest_split_candidate'] == expected['largest_split_candidate']
    )
    result['source_sha256'] = sha256(Path(__file__).read_bytes()).hexdigest()
    path = Path(__file__).with_name('replay-result.json')
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
