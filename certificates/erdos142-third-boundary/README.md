# All extremizers at the next arithmetic-progression boundary

This certificate classifies every largest progression-free subset of an interval of length $N=3k-2$, for every integer $k\ge3$. The source is [ThirdBoundary.lean](ThirdBoundary.lean). **The complete file passed Lean 4.33.1 with exit code 0 and no warnings. All nine audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.**

Write $r_k(N)$ for the largest cardinality of a subset of $[1,N]=\{1,\ldots,N\}$ that contains no progression $a,a+d,\ldots,a+(k-1)d$ with $d>0$. The exact value at this endpoint is

$$
r_k(3k-2)=
\begin{cases}
3k-4,&k\equiv1,4,5\pmod6,\\
3k-5,&k\equiv0,2,3\pmod6.
\end{cases}
$$

The finite value formula is already implied by known mixed van der Waerden thresholds. This artifact focuses on a checked description of **all** sets attaining that value, including the three-omission cases.

## Exact classification

For $k\equiv1$ or $5\pmod6$, the two maximizers are the complements of

$$
\{k-1,2k-1\}\quad\text{and}\quad\{k,2k\}.
$$

For $k\equiv4\pmod6$, the unique maximizer is the complement of

$$
\{k,2k-1\}.
$$

For $k\equiv0,2,3\pmod6$, every maximizer is the complement of three points $x<y<z$ in $[1,3k-2]$, satisfying all of the following:

1. The four remaining consecutive runs have length less than $k$:
   $$x\le k,\qquad y-x\le k,\qquad z-y\le k,\qquad z\ge2k-1.$$
2. Both parities occur among the three omitted points. The point whose parity occurs only once lies in $[k-1,2k]$.
3. At least one of $x,y,z$ is congruent to $1\pmod3$.

The Lean definition `ThreeHoleConditions` writes the parity test as three explicit cases. If $x,y$ have the same parity, then $z$ has the other parity and $z\le2k$. If $y,z$ have the same parity, then $x$ has the other parity and $x\ge k-1$. If $x,z$ have the same parity, then $y$ has the other parity; the consecutive-gap bounds already put $y$ in $[k-1,2k]$.

The theorem `triple_erase_free_iff` proves this three-hole criterion for **every** $k\ge3$, including residues where three-hole sets are smaller than the maximum. `bad_maximizer_iff` uses the exact value to identify precisely the residues where those sets are maximizers. The final `maximizer_iff` combines both cases. Its left side requires interval containment, AP-freeness, and equality with the canonical maximum cardinality.

## Proof idea

The endpoints of a progression force its difference to be 1, 2, or 3. Difference 3 permits just one progression:

$$
1,4,7,\ldots,3k-2.
$$

The gap inequalities meet every difference-one progression. The parity test meets every difference-two progression: the single point in one parity class must hit all progressions in that class, while the two points of the other parity are constrained by the consecutive gaps. A hole congruent to 1 modulo 3 meets the unique remaining progression.

Two disjoint consecutive $k$-blocks force at least two omissions. If exactly two points are omitted, the consecutive gaps leave only three possible pairs. The parity and modulo-three tests reduce these to the displayed residue-dependent pairs. In every other residue class, three omissions are necessary. Three always suffice: $\{k,k+1,2k\}$ meets all three difference classes. The cardinalities then turn the deletion criteria into a full extremizer classification.

## Canonical definition, sources, and scope

The source uses `Set.IsAPOfLengthFree.maxCard`, exactly the abbreviation `Erdos142.r` in the [pinned Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean). It imports AP.Basic directly and does not import an asymptotic answer placeholder.

- The unchanged bodies of `apFree_iff`, `exists_maximizer`, and `card_le_r` originate in **mucoucah's** [R3 reduction at commit 34b452f](https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean).
- General erasure helpers come unchanged from our [critical-interval certificate at commit 24d822e](https://github.com/RobVanProd/open-math-agents/blob/24d822e862d1f637ca5f497c78b6a8d02f04d492/certificates/erdos142-critical-extremizers/CriticalInterval.lean). The block upper-bound proof is also unchanged from our checked second-band certificate.
- **sturdy4days'** [Diagonal.lean at commit 5a28d31](https://github.com/sturdy4days/open-math-agents/blob/5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7/research/Erdos142/Diagonal.lean) provides related exact-cardinality families.
- The numerical threshold is covered by Landman, Robertson, and Culver, [Some New Exact van der Waerden Numbers](https://arxiv.org/abs/math/0507019), *Integers* 5(2) (2005), A10, Section 3, specializing their theorem to $r=3$ and $k>3$. The remaining $k=3$ case is elementary.

The three-hole criterion was developed and checked independently within our team before assembly with the maximum-cardinality proof. An independent exhaustive check visited all 4,793,472 subsets in the six intervals for $3\le k\le8$, confirming the exact maxima, every maximizer, and both deletion criteria.

This is a finite structural result with growing progression length. It gives no improved fixed-$k$ asymptotic bound, does not solve Erdős #142, and makes no claim of new mathematical priority.

## Verification

The complete source checked successfully with Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. [verification.json](verification.json) records the exact successful command, frozen source hash, pins, and full axiom output. [lean-check.log](lean-check.log) contains that output.

The [independent audit](audit/AUDIT.md) reviews the frozen theorem types, inherited helpers, and scope of prior work. Its [source audit](audit/source-audit.json), [exhaustive checker](audit/check_boundary.py), and [saved results](audit/boundary-results.json) are included. The separately checked [three-hole helper](support/ThreeHoleCriterion.lean) is preserved with its [verification record](support/ThreeHoleCriterion-verification.json) and [log](support/ThreeHoleCriterion-final.log).

The principal endpoints, in namespace `Erdos142ThirdBoundary`, are `triple_erase_free_iff`, `pair_pattern_iff`, `r_third_boundary`, `good_maximizer_iff`, `bad_maximizer_iff`, and the complete `maximizer_iff`. The source also audits `boundary_step`, `pair_erase_free_iff`, and `three_hole_witness`.

To reproduce in the pinned Formal Conjectures environment with AP.Basic and its dependencies available, run `lake env lean /absolute/path/to/ThirdBoundary.lean`. The larger tactic heartbeat allowance is scoped to the three-hole proof; it changes no definition or logical assumption. The numerical enumeration is separate from the Lean proof, which applies to every $k\ge3$.
