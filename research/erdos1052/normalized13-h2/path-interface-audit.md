# Resource-priced path bound: source audit and formalization route

## Result

The proposed argument has a credible small generic extension of the actual ancestor proof. The existing `path_bound` and `master_gen` cannot be called unchanged with damped local factors, but their combinatorial proof does not require those factors to be at least one. Nonnegativity is enough. No corresponding general resource-priced theorem was found in the inspected actual ancestor sources.

This is a static mathematical audit and exact-rational feasibility check. It is not a Lean verification of the proposed new argument.

## Actual source inspected

`round9/setup/reduction-sources/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean`, SHA-256 `6e641f7ea1c14b4936014ba3273024c044e5ba56d3abe0eff90f729e6b4518ef`, credited to @adammcarter.

Relevant declarations are `path_bound`, `B_step`, `exists_child`, `facts`, `master_gen`, `mersenne_small`, `mersenne_bound`, `budget3`, and `leaf3_bound`. The existing budget lemmas control selected leaves, with a few explicit deductions for an interior supplier. They do not charge every vertex of every supplier path through a generic local factor.

## Minimal general path interface

For `P : Finset ℕ`, a child map `g : ℕ → ℕ`, and rational functions `w β`, the sufficient hypotheses are:

1. `0 ≤ w p` for `p ∈ P`.
2. If `p ∈ P` and `g p ∈ P`, then `g p < p`.
3. The child map is injective on edges whose child lies in `P`.
4. `w p ≤ β p` for `p ∈ P`.
5. `w (g p) * β p ≤ β (g p)` on every selected edge.

The conclusion is

`∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q`.

The existing proof is an induction on cardinality, removing the minimum vertex. Its set identities and uniqueness argument transfer literally. Replace its local factor `1 + 1/p` by `w p`; derive `0 ≤ β p` from hypotheses 1 and 4 instead of deriving strict positivity from `1 + 1/p ≤ β p`. The product monotonicity steps require only nonnegative factors. No step needs `1 ≤ w p` or `1 ≤ β p`.

This extension is roughly the size of the existing 85-line path proof. It should remain separate from the arithmetic certificate.

## Normalized exponent-13 application

Use the existing `facts` and `exists_child` with `N = {3,23}`, `K = 3^8 * 23`, and `K' = 2^18`. The registered balance equation has exactly this form. All ordinary odd prime children outside `{3,23}` still have unique suppliers and decrease, so the graph hypotheses remain unchanged.

For arbitrary rational prices `s,t ≥ 1`, set

`price p = s^((p+1).factorization 3) * t^((p+1).factorization 23)`

and `w p = (1 + 1/(p:ℚ)) / price p`.

The supplied budget is `Σ v₃(p+1) ≤ 8`. The balance equation also gives

`v₂₃(2^a+1) + Σ p∈Q, v₂₃(p+1) = 1`,

because 23 is excluded from `Q`, each member of `Q` is prime, and the right-hand core contains precisely one factor of 23. Hence the second sum is at most one.

Multiplying the local factors back therefore gives the valid bound

`2 ≤ (1+2^(-a)) * (2^18/(3^8*23)) * s^8 * t * ∏ q∈L, β q`.

This charges resources along every path, including interior vertices. The product identity uses `Finset.prod_div_distrib`, `Finset.prod_mul_distrib`, and the installed lemma `Finset.prod_pow_eq_pow_sum`; exponent monotonicity uses prices at least one.

With the simpler prices reported by known_candidate, `s = t = 201/200`, use a single natural cost

`cost p = (p+1).factorization 3 + (p+1).factorization 23`.

Its total is at most nine, the local factor is `alpha p / (201/200)^cost p`, and the external price is `(201/200)^9`. This removes a second price variable without losing the reported strict numerical bound.

## Important clipping simplification

Suppose an already certified weight `β` satisfies `w ≤ β ≤ B`, where `B(p)=(p+1)/(p-1)`, and the priced edge condition. Define

`βclip p = min (β p) (B p / price p)`.

Then `w ≤ βclip ≤ B`, and the edge condition remains valid. Indeed, on an edge from supplier `p` to child `c`,

`w(c)*βclip(p) ≤ w(c)*β(p) ≤ β(c)`

and, by the unchanged `B_step`,

`w(c)*βclip(p) ≤ alpha(c)*B(p)/price(c) ≤ B(c)/price(c)`.

These two inequalities give the required bound by their minimum. Positivity of the price justifies division throughout.

For the original searched prices, `B(500)=501/499 ≤ 20083/20000 ≤ 4023/4000`. Thus every root `p ≥ 500` with positive 3- or 23-cost satisfies `βclip p ≤ 1`. The same conclusion holds for the simpler common price `201/200`.

Such optional roots need no infinite product estimate: replacing their root factor by `max 1 (βclip p)` makes it exactly one. This operation is for the final root-product estimate only; do not assume the clipped path weight itself is at least one.

## Remaining roots and exact feasibility check

Under the excluded-prime list and the budgets, the possible roots below 500 are

`31,47,53,71,107,127,137,191,367,383,431`.

Only `31,47,53,71,127,137,191` contribute a factor above one in the current exact-price data. The other four have clipped weight at most one. All remaining non-Mersenne roots have weight at most one by the preceding argument.

For the Mersenne roots, the existing `mersenne_small` gives the only possibilities below 8191 as `3,7,31,127`; 3 and 7 are excluded here. The existing tail proof supplies `2048/2047` for every root at least 8191. The unchanged `mersenne_bound` can be applied to a bound function set to one at excluded 3 and 7 and to `max 1 βclip` elsewhere. On actual Mersenne roots it remains at most `B`.

An independent Fraction computation using known_candidate's `dual-results.json`, its exact root weights, clipping, and this coarser Mersenne tail gives

`1.9975649975511263 < 2`.

This check uses only the seven active finite roots and the factor `2048/2047`, with the original prices `s=20083/20000`, `t=4023/4000`, and successor cutoff 200000. It confirms that a large mixed-root tail certificate is unnecessary. Known_candidate subsequently reported that the common price `201/200` and cutoff 20000 also close, at approximately `1.9986607050150045`; its exact record is in the separate compact-price analysis.

## Remaining formal work

The graph extension and scalar cancellation are modest and use genuine existing ancestor proofs. The substantial remaining work is a complete finite successor-weight certificate, together with the small root classification. The numerical best successor for a vertex is not by itself such a certificate: every admissible supplier, and every supplier above the cutoff, must satisfy the edge bound. The current fallback `B(max(cutoff+1,2*c-1))` is mathematically safe for unscanned suppliers, by `two_mul_le` and `B_anti`.

The finite proof must also justify any recursive exclusion of a small prime from the admissible list using `facts`: each ordinary odd child is itself in `Q`, no such child occurs twice in a successor, and all excluded primes really are absent. These conditions are present in the actual normalized target, but must be carried into the finite certificate explicitly.

No source, proof, or canonical module was changed during this audit. No Lean/Lake process or remote mutation was run.
