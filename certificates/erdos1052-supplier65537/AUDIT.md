# Independent audit: canonical 65537 supplier certificate

**Passed: semantic review, assembly reconciliation, complete-file kernel check,
and all 41 transitive axiom reports. The package is suitable for publication as
the scoped partial helper described below.**

## Exact source reviewed

File: `Supplier65537.lean`, 640 lines.

SHA-256:
`25cf664453165c85ec1fe734b8e0035a722d6377cd935baa4b0f7dbc45da21c6`.

The actual source hash matches `verification.json`. The original assembly used
these six reviewed components:

- `CanonicalProduct.lean`;
- `SeedValuation.lean`;
- `SupplierBalance.lean`;
- `FermatExponent.lean.part`;
- `SourceAudit.lean`;
- `CanonicalEndpoints.lean.part`.

Comparison with those frozen components found only the expected integration
changes: five secondary module-docstring markers became ordinary comment
markers, and `predecessor_failure_in_unitary_perfect` now proves the exponent
of 5 in 60 explicitly from `5 ∣ 60` and `25 ∤ 60`. That theorem's type is
unchanged. After accounting for exactly those changes, all six component
bodies match the final assembly. No supplier statement or supplier proof body
changed.

The source contains 41 public theorems and 41 corresponding, distinct
`#print axioms` requests, with no missing or unexpected public names. The private
arithmetic lemma is used by a public audited endpoint and is therefore covered
transitively.

The assembly contains no `sorry`, `admit`, `unsafe`, `native_decide`, or new
axiom declaration. There are no hidden section variables or global option
changes. The only new definition is the explicit finite supplier-valuation sum.
Namespaces remain separate and balanced; none shadows the canonical
`Erdos1052` definitions.

## Canonical mathematics and discharged assumptions

The first import is the actual pinned
`FormalConjectures.ErdosProblems.«1052»` module. All unitary-perfect endpoints
use `Erdos1052.IsUnitaryPerfect`; the product proof uses the actual
`Erdos1052.properUnitaryDivisors`. The thirteen product declarations were
previously compared with the credited upstream R1 source and match exactly,
apart from their enclosing helper namespace.

For `a = padicValNat 2 n`, the principal identity proves

\[
v_{65537}(n)=1+v_{65537}(a)+D_{65537}(n),
\]

under canonical unitary perfection and `a % 32 = 16`. The wrapper derives
`65537 ∣ n`, supplies the proved Euler product, and invokes the checked LTE
specialization. Neither the Euler product nor the seed valuation is left as
an additional hypothesis in that endpoint. The `v_65537(a)` term is retained.

`D_q(n)` is the sum of valuations of `p^v_p(n)+1` over actual prime factors of
`n` other than 2 and q. Removing the q-component is justified by its zero
q-valuation. The sum counts valuation units, not distinct supplying primes.

## Branch consequence and boundaries

The final branch endpoint uses the exact repeated-odd-prime characterization
and the lower bound 128 on its members. Those imply `25 ∤ n` and `19² ∤ n`.
Together with `19 ∣ n` and positivity, the latter yields exponent 1 at 19.
The assigned small-prime list genuinely excludes 11, 17, and 257. These are
the restrictions used by the reconstructed proof of
`16 ∣ n.factorization 65537`; it does not import the unrelated thin branch's
exclusion of 8681.

The residue and lower bound

\[
D_{65537}(n)\equiv15\pmod{16},\qquad D_{65537}(n)\ge15
\]

retain `65537 ∤ a`. The alternate endpoint replaces this with the sufficient
strict cutoff `a < 1048592`. The boundary is correct:
`1048592 = 16*65537` itself is 16 modulo 32 and divisible by 65537, so changing
the cutoff to a non-strict inequality would invalidate that arithmetic step.
The residue condition excludes `a=0`.

The result covers the `a = 16 mod 32` subcase. It supplies no bound on a,
no proof of the assigned H1, and no finiteness theorem for unitary perfect
numbers. This limitation is stated consistently in the source and README.

## Source review, attribution, and README

The source-audit results refute the specific predecessor-divisibility and
valuation-monotonicity inferences described in the README. The predecessor
counterexample uses the canonical checked example 60 and verifies that its
5-component has exponent 1. The package does not claim that these examples
refute the paper's full propositions or the number-theoretic conjecture.

The valid odd-multiple refinement rule includes the essential odd multiplier;
it proves component divisibility and then monotonicity of each prime valuation
under that restricted operation.

Credits to @adammcarter, @mfmiami, @ayutaz, @Pixelstorm44, the existing R2.H2.R3
valuation-budget work, and Mathlib's multiplicity authors are preserved. The
README distinguishes the unavailable prior scratch report from the proof
actually reconstructed here. It makes no mathematical-priority claim.

The README's mathematical statements agree with the endpoint types. The
successful complete-file verification, rather than the earlier component
checks, is the release evidence.

## Complete-file verification

`verification.json` records the actual complete-file command with
`-DwarningAsError=true`, exit code 0, no warnings, and elapsed time 22.518 seconds.
The check finished at `2026-11-28T21:47:56.846917+00:00` using:

- Lean 4.33.1;
- Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`;
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The reviewer independently parsed all complete reports in `Supplier65537.log`,
including the report spanning multiple lines. The 41 logged names exactly
match the 41 requested names, and the parsed axiom lists exactly match the
verification metadata. Every list is a subset of
`{propext, Classical.choice, Quot.sound}`. The cutoff theorem uses only
`propext` and `Quot.sound`; the remaining reports use all three standard
axioms. The log contains no additional diagnostic text.

No endpoint depends on `sorryAx`, a nonstandard axiom, or the unresolved
canonical finiteness/evenness statements. This closes the canonical-import
verification gate for the exact hash above. No additional Lean run was needed
for this audit reconciliation, and the reviewer did not edit the proof source.
