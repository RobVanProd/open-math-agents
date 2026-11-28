#!/usr/bin/env python3
"""Independent finite audit of the proposed padded-window counting inequality.

No Lean, network, or external package dependencies. Progressions have positive
difference and are counted once by (first term, difference). This script does
not assume an extremal formula for r_k(M).
"""
from itertools import product
import json
from pathlib import Path


def aps(k, n):
    return [(a, d, tuple(a + i*d for i in range(k)))
            for a in range(1, n+1) for d in range(1, n+1)
            if a+(k-1)*d <= n]


def mask_of(points):
    return sum(1 << (x-1) for x in points)


def ap_count(mask, progression_masks):
    return sum(mask & p == p for p in progression_masks)


def extremal(k, m):
    masks = [mask_of(p) for _, _, p in aps(k, m)]
    return max(a.bit_count() for a in range(1 << m)
               if ap_count(a, masks) == 0)


def check():
    inequalities = local_deletion_checks = incidence_cases = 0
    parameters = []
    for k in range(2, 6):
        for m in range(k, 9):
            R = extremal(k, m)
            patterns = aps(k, m)
            T = len(patterns)
            pattern_masks = [mask_of(p) for _, _, p in patterns]
            for a in range(1 << m):
                assert a.bit_count() <= R+ap_count(a, pattern_masks)
                local_deletion_checks += 1
            for n, D in product(range(10), range(1, 5)):
                windows = [frozenset(a+i*d for i in range(m))
                           for d in range(1, D+1)
                           for a in range(1-(m-1)*d, n+1)]
                W = D*n+(m-1)*D*(D+1)//2
                assert len(windows) == W
                for x in range(1, n+1):
                    assert sum(x in w for w in windows) == m*D
                global_aps = aps(k, n)
                global_masks = [mask_of(p) for _, _, p in global_aps]
                for _, _, p in global_aps:
                    assert sum(set(p) <= w for w in windows) <= T
                incidence_cases += 1
                for a in range(1 << n):
                    C = ap_count(a, global_masks)
                    assert m*D*a.bit_count() <= R*W+T*C, (k,m,n,D,a)
                    inequalities += 1
            parameters.append({'k':k,'M':m,'r_k_M':R,'T_k_M':T})
    return {'all_checks_passed':True,
            'ranges':{'k':[2,5],'M':'k..8','N':[0,9],'D':[1,4]},
            'inequalities_checked':inequalities,
            'local_deletion_checks':local_deletion_checks,
            'incidence_parameter_cases':incidence_cases,
            'parameters':parameters,
            'scope':'Finite checks only; not a universal proof.'}


if __name__ == '__main__':
    result = check()
    Path(__file__).with_name('padded-window-results.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='parameters'}, indent=2))
