"""Independent, standard-library-only arithmetic audit; does not invoke Lean.

Run from any directory with Python 3. It writes results.json beside this file.
Trial division verifies the small finite tables; Fraction verifies all bounds.
This checks arithmetic and assumptions, not a Lean certificate.
"""
from fractions import Fraction as Q
from math import isqrt, prod
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "weight-data.json"
given = json.loads(DATA.read_text())


def divisor(n):
    return next((d for d in range(2, isqrt(n) + 1) if n % d == 0), None)


def prime(n):
    return n >= 2 and divisor(n) is None


def factor(n):
    out = []
    while n > 1:
        d = divisor(n)
        if d is None:
            out.append(n)
            break
        out.append(d)
        n //= d
    return out


def f(n):
    return Q(n + 1, n)


def B(n):
    return Q(n + 1, n - 1)


core = [3, 5, 7, 19, 31, 223, 607, 3967]
F = prod(map(f, core))
assert all(prime(p) for p in core)
assert F == Q(given["core_abundance"])
assert F * Q(5057, 5056) - 2 == Q(1566, 42421189873)

specs = [
    (223, 897, [p for p in range(3, 449) if prime(p) and p not in {223, 257}], [1783]),
    (3967, 32, [3, 5, 7, 11, 13], [7933]),
    (607, 64, [3, 5, 7, 11, 13, 17, 19, 23, 29, 31], [1213, 19423]),
    (19423, 8, [3], []),
    (16447, 13, [3, 5, 7, 11], []),
]
tables = []
for c, K, guards, expected in specs:
    assert prime(c)
    assert all(prime(r) and r not in {2, 257} for r in guards)
    if c == 223:
        assert all(r <= 5056 and (r < c or r not in core) for r in guards)
    else:
        assert all(r < c for r in guards)
    survivors = [t for t in range(K)
                 if (c * t) % (c * c) and all((c * t) % r for r in guards)]
    even = [t for t in survivors if t % 2 == 0]
    pairs = [(t, max(c * t - 1, 0)) for t in survivors
             if prime(max(c * t - 1, 0))]
    assert [p for t, p in pairs] == expected
    assert all(t % 2 == 0 for t, p in pairs)
    tables.append({"c": c, "K": K, "guards": guards,
                   "all_surviving_quotients": survivors,
                   "even_surviving_quotients": even,
                   "prime_exceptions": pairs,
                   "composite_even_survivors": {
                       str(c*t-1): factor(c*t-1) for t in even
                       if not prime(c*t-1)}, "far_bound": c*K-1})

weights = {
    3: prod(map(f, [3, 5, 19, 607, 19423])) * B(155383),
    5: prod(map(f, [5, 19, 607, 19423])) * B(155383),
    7: f(7) * f(223) * B(200001),
    19: prod(map(f, [19, 607, 19423])) * B(155383),
    31: f(31) * f(3967) * B(126943),
    223: f(223) * B(200001),
    607: f(607) * f(19423) * B(155383),
    3967: f(3967) * B(126943),
    16447: f(16447) * B(200001),
    19423: f(19423) * B(155383),
}
assert all(f(p) <= w <= B(p) for p, w in weights.items())
assert all(weights[int(p)] == Q(w) for p, w in given["special_weights"].items())
edges = [(3, 5), (5, 19), (19, 607), (7, 223), (31, 3967), (607, 19423)]
assert all(f(c) * weights[p] == weights[c] for c, p in edges)
assert f(607) * B(38847) <= weights[607]

small_tail_specs = [
    ("mersenne", 1, 31, [3, 7, 31, 127, 8191, 131071, 524287]),
    ("one257", 257, 22, [4111, 16447, 263167, 16842751]),
    ("square257", 257**2, 15, [528391, 2113567]),
    ("cube257", 257**3, 7, []),
]
tail_tables = []
for name, base, K, expected in small_tail_specs:
    ps, others = [], []
    for k in range(K):
        n = 2**k * base - 1
        if prime(n):
            ps.append([k, n])
        else:
            d = divisor(n) if n >= 2 else None
            assert n < 2 or (1 < d < n and n % d == 0)
            others.append({"k": k, "n": n, "proper_divisor": d})
    assert [n for k, n in ps] == expected
    tail_tables.append({"name": name, "base": base, "exponent_upper_exclusive": K,
                        "prime_exceptions": ps, "nonprime_certificates": others})

tail_factors = [B(p) for p in [263167, 524287, 528391, 2113567, 16842751]] + [
    Q(2**31, 2**31 - 4),
    Q(538968064, 538968062),
    Q(2**14 * 257**2, 2**14 * 257**2 - 2),
    Q(2**6 * 257**3, 2**6 * 257**3 - 2),
    Q(257**4, 257**4 - 3),
]
C = prod(tail_factors)
assert C == Q(given["tail_constant"])
W = weights[3] * weights[7] * weights[31] * B(131071) * weights[16447]
prefactor = (1 + Q(1, 2**24)) * (1 + Q(1, 257**32))
upper = prefactor * W * C
assert upper == Q(given["bound"]) < 2
oldC = B(131583) * B(264195) * Q(16974593, 16974590) * Q(524288, 524284)
assert prefactor * W * oldC > 2

report = {
    "status": "all assertions passed; Python arithmetic audit, not Lean verification",
    "audited_weight_data_sha256": hashlib.sha256(DATA.read_bytes()).hexdigest(),
    "core": core, "core_product": str(F),
    "cutoff_5056_excess_over_two": str(F * Q(5057,5056) - 2),
    "successor_tables": tables,
    "weights": {str(p): str(w) for p, w in weights.items()},
    "forced_edges": edges,
    "far607_weight_slack": str(weights[607] - f(607)*B(38847)),
    "tail_tables": tail_tables,
    "tail_factors": [str(x) for x in tail_factors],
    "tail_constant": str(C), "exact_upper_bound": str(upper),
    "exact_gap_below_two": str(2-upper), "upper_decimal": float(upper),
    "old_tail_upper_decimal": float(prefactor * W * oldC),
}
(HERE / "results.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"], "upper": float(upper),
                  "gap": float(2-upper), "tables": len(tables),
                  "tail_families": len(tail_tables)}))
