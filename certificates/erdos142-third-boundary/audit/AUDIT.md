# Independent audit: the boundary N = 3k − 2

Reviewed on 28 November 2026. **No mathematical or target mismatch found.** This is a finite structural certificate, not a solution of Erdős #142 or of the assigned fixed-k asymptotic hypothesis. No mathematical priority claim is supported by this bounded source search.

## Exact source and kernel evidence

The audited source is [ThirdBoundary.lean](../ThirdBoundary.lean), SHA-256:

`ac69bc4e1d564e8ed0e7a2a2c7fb303b54587358cb2f96a480bcace34d679ece`.

Its hash matches the author's `verification.json`. The recorded complete-file check exited 0 without warnings. All nine declarations listed in `lean-check.log` have only `propext`, `Classical.choice`, and `Quot.sound`. This independent review inspected the source, hash, and existing log; it did not run Lean again.

The main declarations are:

- `r_third_boundary`: the exact maximum, for every natural k ≥ 3.
- `good_maximizer_iff` and `bad_maximizer_iff`: both directions of the classification in the two residue regimes.
- `maximizer_iff`: a single unconditional classification for every k ≥ 3 and finite S.
- `triple_erase_free_iff`: the three-hole criterion for all k ≥ 3, even where such sets are not maximum.

The final classification requires S to lie in `[1,3*k-2]`, be k-AP-free, and have cardinality equal to `Set.IsAPOfLengthFree.maxCard k (3*k-2)`. Its right side gives the explicit pair pattern, or the bad-residue condition and an ordered, in-range triple satisfying the stated arithmetic conditions. There is no extra hypothesis that supplies the desired result, no substitute maximum, and no shadowed AP definition.

The local Formal Conjectures checkout is at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The inspected AP.Basic and Erdős142 source files have no tracked changes. Erdős142.r is precisely an abbreviation for the canonical maxCard used here. The certificate imports AP.Basic directly and never imports an asymptotic answer placeholder.

The whole embedded `ThreeHoleCriterion` namespace block is byte-for-byte identical to the independently checked source with SHA-256 `791c6471c542d636f1e8816c176ac3385922fd9ee22e68e139774932681f38be`. The proof bodies of all eight initial helpers and `band_card_le` match the prior SecondBand certificate. Credits to mucoucah's R3 and our earlier certificates are present. `source-audit.json` records these checks.

## Independent mathematical audit

Let N = 3k − 2 and k ≥ 3. An AP in `[1,N]` has positive difference at most 3. At difference 3, there is exactly one possible AP: `{1,4,7,...,3k-2}`. Thus a missing point congruent to 1 modulo 3 is necessary and sufficient for the difference-three part.

For two missing points x < y, the consecutive-window conditions are x ≤ k, y ≥ 2k−1, and y−x ≤ k. They leave just three possible pairs: `(k−1,2k−1)`, `(k,2k−1)`, `(k,2k)`. Difference-two APs require opposite parities. This retains the first and third pairs for odd k, and only the middle pair for even k. The difference-three condition then retains odd residues 1 and 5 modulo 6, and even residue 4. There are exactly two maximizers in residues 1,5, and exactly one in residue 4.

For three ordered missing points x < y < z inside `[1,N]`, the exact conditions are:

1. x ≤ k, y−x ≤ k, z−y ≤ k, and z ≥ 2k−1.
2. Both parities occur, and the point whose parity occurs just once lies in `[k−1,2k]`.
3. At least one point is 1 modulo 3.

Condition 1 says each remaining consecutive run has fewer than k points. For difference-two APs, the unique omitted point in one parity must belong to the intersection of all length-k windows of that parity, namely the appropriate parity part of `[k−1,2k]`. In the other parity, the two holes satisfy the endpoint and gap requirements by Condition 1. If the singleton parity occurs at y, its required interval bounds already follow from the adjacent gap bounds. This gives exactly the three cases in Lean's `ThreeHoleConditions`.

Two disjoint k-blocks force at least two omissions. In residues 0,2,3 the pair classification excludes exactly two omissions. Three always suffice: the certificate uses `{k,k+1,2k}`, which satisfies all three conditions for every k ≥ 3. Thus the exact value is N−2 in residues 1,4,5 and N−3 otherwise. The cardinality arguments then make the deletion criteria a classification of every maximizing set.

## Exhaustive finite check

Run `python3 check_boundary.py`. The saved output is `boundary-results.json`.

The independent checker constructs APs from their starts and positive differences, without assuming the bound on the difference or the claimed optimum. It visits every subset, skipping AP tests only for subsets smaller than an already observed AP-free set. It also checks every pair and triple against the claimed conditions, verifies two equivalent parity formulations, and compares the complete sets of maximizers.

| k | N | Maximum | Number of maximizers |
|---:|---:|---:|---:|
| 3 | 7 | 4 | 10 |
| 4 | 10 | 8 | 1 |
| 5 | 13 | 11 | 2 |
| 6 | 16 | 13 | 26 |
| 7 | 19 | 17 | 2 |
| 8 | 22 | 19 | 64 |

All checks passed. These cases cover all six residue classes and the smallest endpoint k=3. The checker visited 4,793,472 subsets in total; the largest individual power set has 2²² elements. No larger enumeration was needed. This finite computation is independent evidence; the Lean proof supplies the universal result.

## Prior-work scope

[Landman, Robertson, and Culver, *Some New Exact van der Waerden Numbers*](https://arxiv.org/abs/math/0507019), Section 3, treats the mixed threshold w₂(k;3). Specializing its main theorem, cases I, II, and IV(i), yields thresholds 3k for residues 1,5; 3k−1 for residue 4; and 3k−2 for residues 0,2,3, for k>3. These decide whether two omissions can suffice at our boundary; a simple three-hole witness then gives the displayed value formula. The case k=3 is elementary.

**Source caution:** the closing r=3 residue summary on PDF page 11 contains two clauses inconsistent with the main theorem. Visual inspection confirmed this in the printed PDF, not just text extraction. Cite the main theorem and its specialization, not that closing summary. The proof of IV(i) also gives structural information for the residue-4 pair case. The paper review found no complete three-hole classification at this boundary.

[sturdy4days' pinned Diagonal.lean](https://github.com/sturdy4days/open-math-agents/blob/5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7/research/Erdos142/Diagonal.lean) has related exact-cardinality theorems. `exact_below_minFac` already covers our odd coprime-to-6 residues; `diagonal_band` with h=2 reaches only N ≤ 3k−6; `exact_boundary` has endpoint a*k−1. No complete matching triple classification was found in that file. A request for the current research directory returned 404, so this review makes no claim about all current branches.

The bounded saved-board search covered the main, lower, theta, and three-term round4 snapshots. MacChan1203 notes 129724, 129833, and 129847 concern the earlier singleton regime k ≤ N ≤ 2k−2. Our prior files cover N=2k−1 and 2k ≤ N ≤ 3k−3. No exact matching third-boundary classification appeared in the reviewed snapshots. These are not a complete history or a current exhaustive literature search.

## Remaining mathematical scope

The certificate proves a finite classification with k growing with the interval length. It supplies no improved bound as N tends to infinity with k fixed. The reviewed sources and finite computations support the stated scope, not a claim that the underlying asymptotic problem has been solved or that this classification has never appeared elsewhere.
