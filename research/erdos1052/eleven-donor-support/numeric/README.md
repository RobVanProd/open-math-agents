# Exact numerical certificates for exponent-eleven H1

## Result

The published rational bounds pass the **actual `1601/1000` threshold with total ternary budget seven**. No factor restoring a deleted binary-source prime was used. Independently generated sparse potential certificates also cover all 17 cases needed to prove the registered H1.

The files in **`certificates/` are the current handoff data**. `certificates/index.json` lists all 17 successful cases. Other JSON files record exploratory alternatives, including failed choices of weight, and must not be mistaken for the selected proof data.

No Lean compiler was run by this task. Numerical verification is exact Python integer/Fraction computation, and the emitted witnesses are intended for the Lean checker.

## Selected route

1. Exclude `5 ∉ R`.
2. When 5 is present, exclude no successor divisible by 5 and exclude a successor at least 127.
3. The only prime successors below 127 are 19,29,59,79,89,109. Exclude 59,79,89,109. The 19 branch already satisfies the desired conclusion.
4. In the 29 branch, separately force 11,23,31,43,47,61.
5. With core `{5,11,23,29,31,43,47,61}`, force 71. Then force 127,283,367 in that order.

Closure enlarges the 109 branch's known core to `{5,11,109}`. All other automatic core closures are explicitly recorded in each certificate's `known` field.

| Case | Selected upper bound | Overrides | Multiplier rows |
|---|---:|---:|---:|
| no 5 | 1.327839807493 | 7 | 294 |
| no donor of 5 | 1.580660506839 | 8 | 294 |
| donor at least 127 | 1.594525956171 | 8 | 316 |
| donor 59 | 1.594972518365 | 9 | 364 |
| donor 79 | 1.600045301791 | 24 | 677 |
| donor 89 | 1.580660506839 | 9 | 301 |
| donor 109 | 1.558397660378 | 8 | 483 |
| donor 29, omit 11 | 1.470642934113 | 7 | 235 |
| donor 29, omit 23 | 1.565264469993 | 8 | 294 |
| donor 29, omit 31 | 1.546378637270 | 7 | 297 |
| donor 29, omit 43 | 1.596917821934 | 8 | 261 |
| donor 29, omit 47 | 1.587929731610 | 15 | 629 |
| donor 29, omit 61 | 1.599486599216 | 8 | 312 |
| known core, omit 71 | 1.597705831768 | 22 | 966 |
| enlarged core, omit 127 | 1.597598529959 | 12 | 356 |
| enlarged core, omit 283 | 1.600839564800 | 15 | 903 |
| enlarged core, omit 367 | 1.600498057208 | 18 | 821 |

There are 193 overrides and 7,803 multiplier rows across the 17 separate certificates. Many rows and overrides repeat between cases and could be shared, but sharing is not needed for soundness.

## Potential and root product

Write

`w p = ((p+1)/p : ℚ) * rho ^ ((p+1).factorization 3)`.

Use the existing default potential

`beta0 p = (if p % 3 = 2 then (2*p+2)/(2*p-1) else (p+1)/(p-1)) * rho^v3(p+1)`.

Each certificate overrides this only at its `table` entries. The generator verifies **`w p ≤ beta p ≤ beta0 p` for every override**, every live edge inequality `w c * beta p ≤ beta c`, and every analytic tail inequality `w c * B(K) ≤ beta c`, where `B(K)=(K+1)/(K-1)`.

The first forced-owner exploration allowed `beta5 < w5` in the donor89 case when the owner's weighted contribution was below one. That does not fit the existing path theorem. The current generator corrects this by always taking at least `w p`; the final donor89 certificate still passes. This correction is included in every file under `certificates/`.

All cases use **rho = 124/125**, except `seeded_missing_71`, which uses **rho = 199/200**. The latter is a necessary change for this compact route: the fixed 124/125 candidate gave 1.6034498, above the target.

For rho=124/125 the finite possible root set with nontrivial contribution is `{5,11,23,31,47,53,71,127,8191}`. For rho=199/200 add **191**. Some roots are absent in a particular case; `leaf_absent` and its absence DAG specify these. Some mandatory roots have beta below one; they are retained in `root_values`, not replaced by one.

For the negative roots, the default potential is at most one whenever p≥187 for rho124/125, or p≥299 for rho199/200. Below those thresholds, roots have p+1=2^i*3^j with i,j≥1. The extra prime candidates are 17 (forbidden) and 107 (its default potential is below one). This gives precisely the displayed finite sets. In the rho199/200 case 191 must be included.

The Mersenne roots below 2^17 are 3,7,31,127,8191; 3 and7 are forbidden. All roots with exponent at least17 have combined B-bound at most **32768/32767**, by summing `2^(1-i)` and using the product of `(1-x)^(-1)` bound. The selected root product uses this tail. Each `upper` field is the exact rational

`(product of root_values) * (32768/32767) / rho^7`,

and is strictly less than1601/1000. Thus no unbounded tail was dropped.

## Witness schema

For each finite override c, `edges` contains a positive `tail_vertex_lower_bound = K`. Every candidate

`p = 2*k*c - 1`, for `1 ≤ k ≤ floor(K/(2*c))`,

has a natural triple `[tag,q,s]`. Such candidates are exactly all p below K. Every larger p is covered by the analytic B(K) inequality. Tags match the agreed root checker:

| Tag | Meaning |
|---:|---|
| 0 | p is in this override's `allowed` list; the triple is `[0,p,0]`. |
| 1 | q is a proper nontrivial divisor of p. |
| 2 | p is absent by the case hypothesis or the base forbidden set. |
| 3 | q is an absent ordinary prime and q divides p+1. |
| 4 | q is an ordinary prime smaller than c and divides p+1, contradicting the least-predecessor choice. |
| 5 | q is an ordinary prime and q² divides p+1. |
| 6 | q divides both p+1 and s+1, where s is in the known core and p≠s. |
| 7 | p is outside the core and 3^(tokens+1) divides p+1; q records tokens+1. |
| 8 | q is a prohibited successor divisor from the no-supplier hypothesis. |

Here ordinary means prime and different from2,3. `tokens = 7 - spent3`. All of the numerical conditions above were independently rechecked after generation.

The no-donor certificate sets beta5=w5 exactly. Its c=5 edge entry has mode `no_supplier` and no rows. A mode `spent_owner` entry records its unique known owner. If that owner selects c as least predecessor, its live inequality is checked; otherwise an edge with predecessor c is impossible. These modes remove an unnecessary 10,000-row scan.

`derived_absences` is a small list ordered by the absent number. Each tag3 dependency is smaller and appears earlier or is in `base_absent`. The largest case has18 such entries. This replaces the exploratory validity sieve with explicit local lemmas. `live_valuations` gives the exact v3 and beta value of every allowed candidate; there are only3–44 distinct live values per case.

For `donor_ge127`, `base_absent` includes the six prime donors below127. Their absence follows from uniqueness of the chosen donor and its lower bound; no additional arithmetic assumption is introduced.

## Scope audit

The certificates use only prime support, the listed forbidden primes, divisibility of the successor product by `2^b*3^7*prod R`, the resulting ordinary-factor closure/uniqueness/squarefreeness, and the ternary budget. The core and omitted-prime hypotheses are explicit case assumptions. They do not assume an exact unitary-perfect balance, a binary exponent, source separation, or a removed large prime. Those stronger assumptions from the original mathematical note are unnecessary for this registered residual target.

## Reproduction and attribution

`replay_published.py` reads the complete Dolcruz sources saved in `round13/1052-scout` after inspection. Because python-flint is unavailable, it substitutes `sympy.isprime` for that primality backend; all other abundance arithmetic remains exact Fraction computation. `published_replay.json` contains 23 exact bounds and memoized state counts. The final two simple unseeded bounds fail, while the seeded bounds pass; the selected route uses the successful seeded versions.

`weighted_search.py`, `compact_certificate.py`, and `generate_witnesses.py` construct and audit the new sparse potential certificates. Run each with argument100000. `generate_witnesses.py` expects the recorded rho-variant table for the71 case. The original path proof and rational calculations are credited to Dolcruz, with the earlier donor classification credited to Finnders2207. The Lean potential method is based on the checked DPS0340 proof from PR44531 and the shared prime-path framework.
