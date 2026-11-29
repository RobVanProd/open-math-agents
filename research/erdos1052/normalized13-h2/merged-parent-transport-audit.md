# Newly merged parent proof: insert-23 transport audit

## Finding

The transformation `P = insert 23 Q` is mathematically valid and supplies every mathematical hypothesis of the proof's local `saturated_impossible` argument, with `absent = 11`.

There is one concrete interface obstacle: the inspected source does **not** export `OMA.ChainCertificate.saturated_impossible`. It is a `have` inside the proof of the public theorem `OMA.ChainCertificate.eleven_dvd_of_exponent_thirteen`. Its local numerical definitions and certificate are also inside that proof. A direct call to the proposed qualified name therefore is not available from this source.

No Lean compilation was run. This report confirms the source interface and algebraic transformation, not acceptance of a new exact-target proof.

## Exact source evidence

Official path:

`proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.lean`

Retrieved from the official GitHub contents API and verified against Git's blob hash:

- Git blob: `41406842d1ffcadd36d0fab9087e20326d22e4a4`
- SHA-256: `e1fc3e332c7da6119c20ac585b25811bcf07b4a857be360d6d9c2a98fc4b9815`
- Bytes: 44123
- Local exact copy: `NewMergedParentProof.lean`
- Local API record: `new-merged-proof-metadata.json`

The public declarations are `OMA.ChainBudget.path_bound_with_leaf_cost`, `OMA.ChainBudget.path_bound_with_cost`, `OMA.ChainCertificate.eleven_dvd_of_exponent_thirteen`, and the parent's `OMA.solution`. The first two already provide a genuine general additive-cost path theorem, so the separate priced-path exploration should remain parked.

## Local obstruction's hypotheses

The local argument requires:

1. Every member of `P` is an odd prime outside `{3,5,7,13,17,19,103,617,398581}`.
2. `(2^a+1)*2^15*∏(p+1) = 2^(a+1)*3^9*∏p` over `P`.
3. `Σ p∈P, v₃(p+1) ≤ 9`.
4. Its fixed product times `absent` is coprime to 2 and 3.
5. No member of `P` divides `absent`.
6. Its computed `bound absent < 2*scale`.

For `absent=11`, the source supplies the exact kernel-evaluated equality `bound 11 = 1998728997099`, with `scale=10^12`.

## Transport from the registered child H2

The child's prime exclusions include both 23 and 11, hence `23 ∉ Q` and `11 ∉ Q`. Set `P = insert 23 Q`.

**Prime support.** 23 is an odd prime and is not among the local obstruction's exclusions. Every member inherited from `Q` has the required stronger exclusions. Thus hypothesis 1 holds.

**Products.** Distinct insertion gives

`∏ p∈P, p = 23 * ∏ p∈Q, p`

and

`∏ p∈P, (p+1) = 24 * ∏ p∈Q, (p+1)`.

Consequently the desired saturated balance is exactly three times the child's normalized balance:

`2^15 * 24 = 3 * 2^18`

and

`3^9 * 23 = 3 * (3^8 * 23)`.

No division or cancellation assumption is needed; multiply the supplied equality by three and normalize multiplication.

**Budget.** Since `v₃(24)=1`, the new sum is one plus the old sum, so it is at most nine.

**Avoiding 11.** A prime in `P` dividing the prime 11 must equal 11. This contradicts `11 ∉ P`, which follows from `23 ≠ 11` and the child's exclusions. The two coprimality conditions and the numerical inequality are the same closed facts already proved at the end of the merged source.

The child's residue exclusions for `a`, and even its explicit lower bound `a≥17`, are not needed by this transport. The local obstruction derives its own sufficient lower bound from the saturated equation.

## Credible reuse route

The clean source-level route is to extract the existing complete certificate into a theorem about arbitrary `a,P` satisfying the saturated balance, budget, prime exclusions, and absence of 11. Preserve the local definitions, helper proofs, and exact numeric computation; replace only the outer theorem header and its final call to `OMA.E1052.Thirteen.saturated` with the raw hypotheses. The source uses the original unitary-perfect input only in that final call. Then add the short `insert 23 Q` transport wrapper targeting the registered H2.

Alternatively, the original contributor could export this raw obstruction upstream. The already public theorem about `11 ∣ n` cannot be applied directly to an arbitrary normalized pair `(a,Q)` without first reconstructing a unitary-perfect number and proving its factorization properties; that is a different and less direct route.

Any extracted proof must retain the source's credits: @adammcarter for the path induction, @masonhargrave's notes 211448 and 212287 for the no-11 certificate, and the parallel numerical work by @wkblack and @physbuzz documented in the source. It must receive an exact-file compiler and axiom check before being called a new accepted proof. This audit neither takes nor changes a lease and makes no claim about current first-proof eligibility.
