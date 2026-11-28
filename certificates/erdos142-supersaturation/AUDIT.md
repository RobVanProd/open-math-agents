# Final independent audit

Reviewed 28 November 2026. **Pass: no publication-blocking mathematical, target, or proof-integrity issue found.** This review covers the frozen complete file `Supersaturation.lean`, not just its individual components. No additional Lean build or finite enumeration was run for this audit.

## Frozen source and verification

Source SHA-256:

`d766e6fd1aef9751f995ca618d94a27f5185063fa00be24244c424ef0febb5a8`

The current source bytes match the digest in `verification.json`. That record identifies a complete-file Lean run with exit code 0, no warnings, and elapsed time 9.525 seconds. The command uses Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.

All 15 lines in `lean-check.log` match the axiom reports stored in the verification record. Each reports exactly `propext`, `Classical.choice`, and `Quot.sound`, including all three final endpoints. The source has no proof holes, added axioms, `unsafe`, `native_decide`, or `implemented_by`, and no global assumption declaration supplies the result.

## Canonical extremum and actual progressions

The local `r` abbreviation is exactly `Set.IsAPOfLengthFree.maxCard`, as in the pinned Erdős142 source. The final theorem statements name that canonical definition directly. Its underlying maximum ranges over subsets of `Finset.Icc 1 N` satisfying the canonical AP-freeness predicate. The file imports AP.Basic directly and does not import the asymptotic answer placeholder.

`apPairs k A` records a first term in A, a strictly positive difference, and membership of all k terms in A. The finite bound on the difference loses nothing for k≥2: the second term already belongs to A, so its difference cannot exceed the maximum of A. `mem_apPairs_iff` establishes the exact equivalence. Positive differences make the terms distinct, and first term plus difference give each increasing progression one encoding.

All final results assume k≥3. This keeps them inside the range where `apCount` has the stated complete positive-step meaning. They exclude constant progressions and do not count arbitrary reorderings of a progression.

## Padded-window count and coordinate safety

The natural-number representation translates starts by L=(M−1)D. For each positive step d≤D, `windowStarts` represents precisely the intended starts from 1−(M−1)d through N after this translation. The inequality (M−1)d≤L prevents truncation when forming the lower endpoint.

`windowIndices` contains the explicit guard

`L ≤ a + (i - 1) * d`.

Thus subtracting L recovers a genuine coordinate instead of collapsing negative translated coordinates to zero. The point-count bijection uses the guard and the same endpoint bounds. It proves total occupancy exactly M*D*|A|.

`window_ap_maps` transports an internal AP to a positive-step AP in A. The internal first index is at least 1, and the guard justifies every subtraction identity used in that transport.

The multiplicity proof encodes a window/AP incidence by the pair consisting of its global AP and its internal AP pattern. Equal encodings give equal positive internal differences t, so equality t*d=t*d' forces equal window differences. The two lower guards then let equality of translated first terms recover equal window starts. Consequently the encoding is injective, proving that total internal AP counts are at most `intervalAPCount k M * apCount k A`.

`windowFamily_card` proves the exact window count

\[
DN+\frac{(M-1)D(D+1)}2.
\]

The division is natural-number division. The proof explicitly uses the divisibility of D(D+1) by 2 when moving the factor M−1 across it; there is no unproved real-division replacement.

## Main inequality and final theorem wiring

`padded_window_bound` assumes only k≥3 and A⊆`[1,N]`; M,N,D are natural numbers. It combines the proved point count, the canonical finite-removal bound in every window, the exact window-family cardinality, and the proved AP multiplicity estimate. Its conclusion is

\[
MD|A|\le r_k(M)\left(DN+\frac{(M-1)D(D+1)}2\right)
       +T_k(M)C_k(A).
\]

Here T and C are the actual enumerators defined in the file. No counting hypothesis remains in this theorem.

Both concrete quadratic endpoints explicitly supply their arithmetic component's hcount argument by calling `padded_window_bound` for each D. Under M≥k, N≥2(M−1), A⊆`[1,N]`, and the stated factor-two density condition

\[
2r_k(M)N\le M|A|,
\]

`quadratic_supersaturation_sharp` proves

\[
r_k(M)N^2\le8(M-1)T_k(M)C_k(A),
\]

and `quadratic_supersaturation` proves

\[
N^2\le8M^3C_k(A).
\]

The simple version also supplies the independently proved bounds r_k(M)≥1 and T_k(M)≤M². Neither endpoint retains an assumed window inequality or an assumed density theorem. The natural-number choice D=N/(2(M−1)) is guarded by the explicit size assumptions, and its remainder estimates are proved.

## Component preservation and attribution

All declaration bodies shared with `FiniteRemoval.lean`, `WindowCoreCheck.lean`, `WindowMultiplicityCheck.lean`, and `Quadratic.lean` match their frozen component versions. The assembled main proof adds the concrete combination and endpoint instantiations; it does not weaken the component statements through a new definition.

The credited `apFree_iff` and `card_le_r` proof bodies match mucoucah's original R3 reduction. The header preserves that source and commit, credits the classical Varnavides method and Green–Tao Proposition 2.3, and identifies MattGaiser's related orbit/deletion notes without claiming their code was used. It explicitly declines a mathematical-priority claim.

## Scope

This package proves a concrete finite counting inequality and quadratic AP-count bounds for fixed k,M and growing N above an explicit density threshold. It does not prove that a suitable local density threshold exists for every k and every positive density, does not establish a new asymptotic upper bound for r_k(N), and does not solve Erdős #142 or the assigned asymptotic catalog hypothesis.

The existing independent finite checks corroborate the counting model. The complete-file Lean check supplies the universal proof. No further optional tests are needed for the audited frozen source.
