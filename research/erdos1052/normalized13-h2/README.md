# Bounded feasibility scout for the normalized exponent-13 sibling H2

Status: **promising exact-rational calculation, not a Lean proof**. No lease, remote write, compiler invocation, or claim of a solved target was made. Work was limited to the requested short feasibility test.

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2`, the sibling of proof PR51256 in reduction46368. The literal target is saved at `../scout-candidate13/TargetReduction.lean`. An exact-title open-PR search returned no exact match; the returned unrelated title is recorded in `open-pr-check.json`.

## Exact selected bound

Take the rational resource prices **s=t=201/200**, with successor cutoff **20,000**. The conservative calculated upper bound is

```
12016898248363484853847947963084050530304 /
6012475363232435286352574825286865234375
= 1.9986607050150045... < 2.
```

The full rational data, all203 finite weights, and maximizing paths are in `selected-result.json`. Its SHA-256 is `4840b84fe664f0b16ef86ad8156ecabd47dd71d5e568fd8227433d5db86910e7`.

The calculation uses only the normalized balance, a≥17, the excluded-prime conditions, and the 3-adic budget. It does not use the three lists of residue exclusions. The 23-adic budget ≤1 follows from the balance because Q excludes23 and the right-hand constant contains exactly one factor23.

## Proposed formal bridge

Write α(p)=(p+1)/p, B(p)=(p+1)/(p−1), j(p)=v₃(p+1), and l(p)=v₂₃(p+1). Set

```
w(p) = α(p) / (s^j(p) * t^l(p)).
```

Generalize the actual ancestor's `path_bound` from α to any positive local factor w. Its induction needs only w(p)>0, w(p)≤β(p), and w(c)β(p)≤β(c) on each selected supplier edge. The minimum-child map for exceptional set {3,23} remains strictly decreasing and injective away from its roots, by the existing `facts` and `exists_child` lemmas. Thus the same proof gives

```
∏_{p∈Q} w(p) ≤ ∏_{root q} β(q).
```

Restore the removed factors with Σj≤8 and Σl≤1, obtaining a multiplier s^8*t. Combine this with `(1+2^(-17))*2^18/(3^8*23)` from the normalized balance.

Use the generic clipped weight B(p)/(s^j(p)t^l(p)) outside the finite table. It bounds w(p), is positive, and satisfies the generic edge inequality by `B_step` and prices≥1. Within the cutoff, refine it by the finite maximum over supplying primes. Every supplier above the cutoff keeps a full generic B bound; none is assigned weight1 merely because it was not enumerated.

Every cost-bearing root p≥500 has β(p)≤B(500)/(201/200)<1, so it contributes at most1 when bounding an optional root set. The only active finite roots are:

| Root | Exact β |
|---:|---:|
|31|8192/7791|
|47|10241024/10061725|
|53|128012800/126621223|
|71|1280128/1270387|
|127|80008/79375|
|137|14721472/14719431|
|191|320032/319925|

The other admissible positive-cost roots below500 are107,367,383,431; their clipped weights are≤1. Free roots have q+1 a power of2. After the exclusions, the only such roots below8191 are31 and127. The existing Mersenne tail bound **2048/2047** covers all larger free roots. This avoids both an unbounded root search and large mixed-root prime certificates.

## Why the first versions failed

- Generic B weights with only leaf budgets: upper≈2.15191.
- Finite successor weights with only leaf budgets: upper≈2.00860963835; still insufficient.
- Charging costs along whole paths: upper≈1.99701370949 at cutoff200,000.
- Fixed rational prices replace the full integer path-budget optimization. With clipping and the coarse Mersenne tail, cutoff10,000 gives1.999936360058221; cutoff20,000 gives the safer selected margin above. Cutoff5,000 gives2.002471114856734 and fails.

These comparisons isolate the useful ingredient: internal supplier costs must be charged, not just leaf costs.

## Remaining work and attribution

A complete official H2 proof would still need the positive-factor path lemma, the23-adic budget, kernel-checked support/successor certificates, the finite root classification, and the final exact-import guard. SymPy's primality and factorization results in these scripts are exploratory data; they must be replaced by proved Lean certificates. No result here has been registered or submitted.

The proposed argument builds directly on the existing supplier-path method of the ancestor contributors, including @adammcarter, and the exponent-13 normalization by @npnelson and target reduction by @sauronsoul-bit. The compact clipping observation was independently identified by workflow_audit while this calculation was running. No priority claim is made.

Reproduce with `python explore.py`, `python dual_prices.py`, and `python compact_prices.py` from this directory. Exact outputs are in the adjacent JSON files; the floating-point grid chooses candidate prices, and every reported closing inequality is then recomputed with `fractions.Fraction`.
