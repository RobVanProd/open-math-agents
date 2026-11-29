"""Exact bounded audit of the obstruction to an unconditional core abundance cap.

This script verifies finite natural-number divisibility and exact rational
inequalities. It neither invokes Lean nor claims a unitary-perfect example.
"""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
from sympy import factorint, isprime

HERE = Path(__file__).resolve().parent
CORE = [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367]
EXTRA = [463, 487, 733]
R = sorted(CORE + EXTRA)
FORBIDDEN = {2, 3, 7, 17, 67, 83, 331, 661}
lhs = prod(p + 1 for p in R)
rhs_core = prod(R)
factors = {int(p): int(e) for p, e in factorint(lhs).items()}
b = factors[2]
rhs = 2 ** b * 3 ** 7 * rhs_core
abundance = Q(lhs, rhs_core)
unitary_limit = Q(6561, 4096)
source_restore = Q(11778, 11777)
residual_threshold = unitary_limit / source_restore

assert len(R) == len(set(R))
assert all(isprime(p) and p not in FORBIDDEN for p in R)
assert factors[3] == 7
assert rhs % lhs == 0
assert abundance > unitary_limit > residual_threshold
out = {
    'core': CORE, 'extra': EXTRA, 'support': R, 'b': b,
    'all_prime': True, 'avoids_forbidden': True,
    'successor_product': str(lhs), 'prime_product': str(rhs_core),
    'successor_product_factorization': factors,
    'divisibility_rhs': str(rhs), 'divisibility_quotient': str(rhs // lhs),
    'ternary_budget': factors[3], 'abundance': str(abundance),
    'abundance_decimal': float(abundance),
    'unitary_limit': str(unitary_limit),
    'unitary_limit_decimal': float(unitary_limit),
    'gap_above_unitary_limit': str(abundance - unitary_limit),
    'source_restoration_factor': str(source_restore),
    'residual_threshold': str(residual_threshold),
    'residual_threshold_decimal': float(residual_threshold),
    'claim': 'Finite support satisfies the generic residual constraints and full core, but exceeds the original unitary abundance limit.',
    'limitation': 'This is not a unitary-perfect integer; the exact binary-source balance is not imposed.'
}
(HERE/'counterexample.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps(out, indent=2))
