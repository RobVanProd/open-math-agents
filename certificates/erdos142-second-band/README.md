# All extremizers in the second finite interval band

[SecondBand.lean](SecondBand.lean) gives a complete Lean proof of a finite structural result related to Erdős #142. **Lean 4.33.1 accepted the file with exit code 0 and no warnings.** All three main declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

Formalization: **@RobVanProd, assisted by OpenAI Codex (GPT-6 Astra Pro)**. This certificate is a standalone finite helper; it is not an upstream catalog proof of an asymptotic target.

Let $r_k(N)$ be the largest cardinality of a subset of $[1,N]=\{1,\ldots,N\}$ containing no nonconstant $k$-term arithmetic progression. For

$$
k\ge3,\qquad 2k\le N\le3k-3,
$$

we prove $r_k(N)=N-2$ and classify **every** set of that maximum cardinality. The maximizers are exactly

$$
[1,N]\setminus\{x,y\},
$$

where

$$
1\le x<y\le N,\qquad
N-2k+1\le x\le k,\qquad
N-k+1\le y\le2k,\qquad
y-x\le k,
$$

and $x,y$ have opposite parity. The lower bound on $x$ and upper bound on $y$ also follow from the other three gap bounds; they make the constraints for the two parity classes explicit.

The main declarations are in namespace `Erdos142SecondBand`:

| Declaration | Content |
| --- | --- |
| `pair_erase_free_iff` | The exact criterion for deleting two distinct points to leave a free set. |
| `r_second_band` | The canonical maximum is $N-2$. |
| `maximizer_iff` | The displayed pairs give precisely all maximum-cardinality sets. |

The last theorem requires interval containment, AP-freeness, and equality with the canonical maximum. It does not merely describe sets to which no point can be added.

## Why the classification holds

The endpoints of any progression in this band imply $(k-1)d\le N-1<3(k-1)$, so its positive difference is 1 or 2. Deleting $x<y$ leaves three consecutive runs. None has length $k$ exactly when $x\le k$, $y\ge N-k+1$, and $y-x\le k$.

Both parity classes contain a length-$k$ progression, because $N\ge2k$. Two missing points must therefore have opposite parity. The displayed position bounds then ensure that each point lies in every length-$k$, difference-two progression of its own parity. These conditions are also sufficient to meet every progression.

The first two disjoint consecutive $k$-blocks force at least two omissions. Two suffice: for odd $k$, omit $k$ and $2k$; for even $k$, omit $k-1$ and $2k-2$. These pairs work throughout the stated band. The resulting cardinality turns the two-hole criterion into a classification of all maximizers.

At the smallest case, $k=3,N=6$, the theorem gives four maximizers of size 4. For $k=4,N=9$, it gives two maximizers of size 7. The range for $k=2$ is empty, and the theorem explicitly assumes $k\ge3$.

## Scope and credits

This is a finite structural helper. It gives no new fixed-$k$ asymptotic bound and does not solve Erdős #142. No claim of new mathematical priority is made. The source uses `Set.IsAPOfLengthFree.maxCard`, exactly the abbreviation `Erdos142.r` in the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean), and imports AP.Basic directly, without an answer placeholder.

- **mucoucah:** the bodies of `apFree_iff`, `exists_maximizer`, and `card_le_r` are copied unchanged from [reduction R3 at commit 34b452f](https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean).
- The remaining general erasure helpers come unchanged from our [previous critical-interval certificate](https://github.com/RobVanProd/open-math-agents/blob/24d822e862d1f637ca5f497c78b6a8d02f04d492/certificates/erdos142-critical-extremizers/CriticalInterval.lean), which treats $N=2k-1$.
- **sturdy4days:** [Diagonal.lean at commit 5a28d31](https://github.com/sturdy4days/open-math-agents/blob/5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7/research/Erdos142/Diagonal.lean) already gives exact-size formulas covering much of this band. The full structural classification is the focus here.
- **MacChan1203:** event notes 129724, 129833, and 129847 classify maximizers in the preceding range $k\le N\le2k-2$.
- Related finite thresholds appear in Landman, Robertson, and Culver, [Some New Exact van der Waerden Numbers](https://arxiv.org/abs/math/0507019), *Integers* 5(2) (2005), A10, Section 3.

## Verification

[verification.json](verification.json) records the exact successful command, source hash, environment pins, and axiom output. [lean-check.log](lean-check.log) contains that output. The check used Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`; the complete file checked in 3.50 seconds.

In a checkout of that pinned Formal Conjectures environment with AP.Basic and its dependencies built, run `lake env lean /absolute/path/to/SecondBand.lean`. The file ends with the three axiom audit commands.

Separate diagnostic enumeration checked 32,760 pairs over 91 intervals for $3\le k\le15$, plus all 8,000 subsets in the six intervals with $3\le k\le5$. Those computations support the mathematical audit; the Lean proof applies to every parameter in the stated range and does not depend on the enumeration.

An [independent audit](audit/AUDIT.md) reviewed the complete source, theorem types, endpoints, and copied-helper attribution. Its separate optimizer visited all 4,706,112 subsets in the 21 intervals for $3\le k\le8$ and recovered exactly the predicted maxima and all maximizers. The [checker](audit/check_band.py), [results](audit/results.json), and [source comparison](audit/source-audit.json) are included for reproduction. This audit did not repeat the Lean build; it checked the frozen source hash against the recorded kernel run.
