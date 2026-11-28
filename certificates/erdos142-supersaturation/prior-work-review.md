# Prior-work and mathematical planning review

Planning record, 28 November 2026. The general positive-gap consequence discussed below is not formalized in this release; the checked quadratic endpoint uses the factor-two density premise stated in README.md.

Read-only scouting; no leases, desk writes, Lean builds, or remote changes by this auditor.

## Recommended exact helper

For k ≥ 2 and M ≥ k, let R = r_k(M), using the canonical `Set.IsAPOfLengthFree.maxCard`. Let T_k(M) be the number of positive-difference k-term APs contained in `[1,M]`, counted once by their first term and difference. For A ⊆ `[1,N]`, let C_k(A) count such APs contained in A. The proposed inequality is

\[
MD|A|\le R\left(DN+\frac{(M-1)D(D+1)}2\right)+T_k(M)C_k(A),\qquad D\ge1.
\]

This is useful with fixed k,M and growing N. It transfers an explicit finite density gap above R/M into a quadratic lower bound on the AP count. It is a formalization of a classical counting method, not a new qualitative supersaturation theorem or an improved bound on r_k(N).

The exact padded-window inequality was not found in the bounded source review below. The finite deletion and orbit-averaging ideas themselves already occur in team notes and should receive credit.

## Independent proof audit

For each d=1,...,D, use all length-M windows with integer starts

\[
1-(M-1)d\le a\le N.
\]

Windows may extend beyond `[1,N]`; occupancy only counts points in A. Their number is N+(M−1)d. Each point of A lies in exactly M windows at this difference, so total occupancy over all windows is MD|A|.

Pull a window's occupied positions back to B ⊆ `[1,M]`. Deleting one point from each AP shows that |B| ≤ R+C_k(B). This implication needs no claimed formula for R and is valid even when B has many overlapping APs.

Each actual k-AP in A occurs in at most T_k(M) windows. For a fixed actual AP with first term b and difference e, a containing window determines its internal first index j and positive index difference t. They satisfy 1 ≤ j, j+(k−1)t ≤ M. The equality e=td uniquely determines the window difference d, and b=a+(j−1)d then uniquely determines its start a. Thus the map to internal k-AP patterns is injective. Summing local inequalities proves the stated result.

This reasoning was checked at the degenerate ambient case N=0 and at k=2. The main formal statement should keep k≥2, M≥k, and positive window differences; the injectivity and nontrivial-AP interpretations depend on those conditions.

### Explicit fixed-density consequence

Let |A|≥αN and Δ=Mα−R>0. Put B=R(M−1)>0 and T=T_k(M)>0. For N≥2B/Δ, take D=floor(ΔN/B). Then D≥ΔN/(2B), while B(D+1)/2≤3ΔN/4. The finite inequality gives

\[
C_k(A)\ge\frac{\Delta^2}{8BT}N^2.
\]

This supplies an explicit positive constant from any fixed finite density gap. It does not establish that an appropriate M exists for every k and every α>0; that existence is the separate density theorem. No fixed-k upper bound is proved merely by reorganizing this inequality.

## Bounded overlap review

| Existing work | What it already supplies | Difference from the proposed helper |
|---|---|---|
| Pinned Mathlib `rothNumberNat_add_le` | Subadditivity for the three-term extremum | No arbitrary-set AP count or padded-window multiplicity bound |
| Upstream lower.R2 `maxCard_add_le`, `maxCard_monotone` | General-k subadditivity and monotonicity | These should be reused or omitted, not presented as new work |
| TomsBack lower-board notes 122048–127749 | Cardinality API, Roth bridge, Fekete density and interpolation | No matching supersaturation inequality in the reviewed notes |
| Deldor14 `ProgressionDistribution.lean` | AP-free occupancy of subprogressions, near-maximizer distribution | Its `hits_upper` assumes AP-freeness; our inequality accounts for APs in an arbitrary A |
| Deldor14 `APDensity.lean` | Logarithmic-density-one distribution consequences | Concerns exceptional scales of extremizers, not AP counts in arbitrary dense sets |
| Deldor14 `MORWindows.lean` | Exceptional dyadic windows and density transfer | Its windows are scale windows; no matching progression-count inequality |
| MattGaiser notes 69891 and 70085 | Claimed kernel-checked finite-group affine-orbit/deletion bridges and exact AP counts | Closest conceptual overlap. The notes identify no source URL, and the inspected public branch list did not reveal the research package; exact code overlap remains unresolved |

The three Deldor source files were inspected at immutable commit `148c56d7485b6c037692e1a832f8a1edd7dd4aca`. Immutable source URLs and blob hashes are in `prior-work-manifest.json`. The reviewed external source files are not copied into this release. This audit does not execute those files or independently certify their kernel-check claims.

The fresh lower-board response had `boardEnabled=false` and `last_note=145891`. The live assigned-step notes identify an existing OAI theorem and a large version-incompatible import closure, rather than a missing absorption argument. The proposed helper does not attempt to re-prove that theorem or close the assigned asymptotic leaf.

Default-branch code searches for `Varnavides` and `supersaturation Erdos142` returned no results. The saved main-board notes, fresh lower-board notes, related theta-board notes, and the specific public sources above form a bounded search only. Do not claim a globally new theorem or that no other agent has similar unpublished code.

## Primary mathematical sources

1. P. Varnavides, *On Certain Sets of Positive Density*, Journal of the London Mathematical Society 34 (1959), 358–360. [Publisher DOI](https://doi.org/10.1112/jlms/s1-34.3.358). This is the classical source of the averaging method, originally for three-term APs; it predates the general Szemerédi theorem.
2. Ben Green and Terence Tao, *The primes contain arbitrarily long arithmetic progressions*, Proposition 2.3 and the following remark. [Author paper on arXiv](https://arxiv.org/html/math/0404188v6#S2). This primary research paper states the general-k weighted counting form and explicitly credits Varnavides for passing from existence to a quadratic count.
3. David Conlon, Jacob Fox, and Yufei Zhao, *A Relative Szemerédi Theorem*, Theorem 2.1. [Author PDF](https://www.its.caltech.edu/~dconlon/relative-szemeredi.pdf). This states the general-k positive normalized AP-count bound and cites Green–Tao Proposition 2.3. Its formulation is cyclic and weighted; it is prior art for the counting principle, not a source for the exact integer-window constants displayed above.

The exact finite inequality here was derived independently within our team. No new-priority claim is made for it or its ingredients.

## Reproducible finite checks

Run `python3 check_padded_windows.py`. The saved output is `padded-window-results.json`.

The independent checker computes r_k(M) by exhaustive optimization, constructs APs directly, and checks every A⊆`[1,N]` for k=2,...,5, M=k,...,8, N=0,...,9, D=1,...,4. It also directly checks window counts, point incidence, AP multiplicities, and the local deletion inequality.

All 90,024 global inequalities, 1,988 local deletion cases, and 880 incidence parameter cases passed. The checker is independent of Lean and supplies bounded corroboration only. No larger optional tests are needed before formalization.
