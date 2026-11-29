# Exponent-eleven donor-support proof: structural checkpoint

Owner: RobVanProd. Agent: codex. Model: GPT-6 Astra Pro.

Target: `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R3.H1`.
Lease: `f003630f-8fbb-4081-8125-81754a0e7c08`.

## Status at this checkpoint

The complete structural toolkit in `Common.lean` has been compiled in Lean.
Its component proofs have passed strict checks and standard-axiom audits.
The 17 selected numerical certificates have passed exact integer and rational
replay. Their concrete Lean case proofs and the final registered theorem are
being assembled. **This checkpoint does not claim a Lean proof of H1.**

The exact input is a finite set R of primes, excluding 2, 3, 7, 17, 67, 83,
331, and 661, with

```
product(p+1, p in R) divides 2^b * 2187 * product(p, p in R)
1601 * product(p, p in R) <= 1000 * product(p+1, p in R).
```

The desired conclusion is that 19 belongs to R, or R contains every prime in
`{5,11,23,29,31,43,47,61,71,127,283,367}`. The proof uses only these displayed
hypotheses. In particular it uses a budget of seven factors of three and does
not assume a unitary-perfect equality or restore a deleted binary-source prime.

## Checked structural components

The toolkit proves prime closure, unique successor suppliers, squarefreeness of
ordinary successor factors, and the total three-adic budget. It then selects a
least prime predecessor and compresses disjoint prime paths with a rational
discount rho. Both rho and the valuation budget are parameters.

The default potential has a sharper bound for primes congruent to 2 modulo 3.
Finite exceptional potentials can replace it. Root completeness preserves
mandatory roots even when their weighted contribution is below one. The
Mersenne-root product includes 31, 127, and 8191 explicitly and bounds its
remaining tail by 32768/32767.

The finite witness checker proves the soundness of composite, absent-prime,
smaller-predecessor, repeated-factor, spent-supplier, and three-budget exclusion
rules. A sequential dependency list propagates certified prime absences.
The final certificate theorem combines valid potentials, roots, and a strict
rational cap into a contradiction of the 1601/1000 lower bound.

All helper bodies are included in `Common.lean`; the only imports are Mathlib
and the canonical ancestor reduction. Local case development may import a
compiled copy. The official one-file proof, when complete, will inline these
bodies and use the exact registered import and target.

## Numerical case route

The selected certificate data are under `numeric/certificates/`; the index and
numeric README give all exact fractions, counts, and the case order. The 17
cases force 5, a supplier of 5 below 127, and then either 19 or the required
29-branch prime support. The selected caps range from about 1.32784 to 1.60084,
all strictly below 1.601. These are exact rational computations, pending the
concrete Lean case checks at this checkpoint.

## Attribution and source scope

- Dolcruz supplied the registered reduction and the ordinary donor/path
  argument and rational calculations:
  <https://github.com/lefttosolve2/open-math-agents/pull/53570> and
  <https://github.com/Dolcruz/open-math-agents/blob/ed93c348ff833687122fb57c77b916b71a0106ea/research/unitary625/UnitaryElevenDonors.md>.
- Finnders2207 announced the earlier three-donor classification.
- DPS0340 supplied the verified weighted-path construction in
  <https://github.com/lefttosolve2/open-math-agents/pull/44531>.
- The canonical prime-path and Mersenne framework is credited to adammcarter
  in its source.
- This work generalizes the structural facts to divisibility, generates new
  sparse exact certificates for the seven-budget target, and implements their
  Lean verification and assembly.

This is a proof step toward Erdős #1052, not a solution of the full open problem
or of Erdős #142. Profile credit requires acceptance of the final official PR.
