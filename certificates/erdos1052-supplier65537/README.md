# Exact 65537 supplier accounting for Erdős #1052

This package develops a concrete partial constraint for the unitary-perfect-number
branch assigned during the November 2026 Erdős event. It proves an exact
prime-valuation identity and derives a residue and lower bound for the
contribution of the other odd prime-power components.

**Verification:** the complete 640-line canonical source passed Lean with warnings
treated as errors, exit code 0, in 22.518 seconds. All 41 requested theorem
reports contain only `propext`, `Classical.choice`, and `Quot.sound` (some use a
subset). No theorem depends on an unresolved canonical statement. The exact
source, complete log, verification record, and independent audit are included.

## Definitions

A positive integer \(n\) is unitary perfect if its proper unitary divisors sum to
\(n\). A divisor \(d\mid n\) is unitary when \(\gcd(d,n/d)=1\). The final source
imports the original `Erdos1052.IsUnitaryPerfect` definition from the pinned
Formal Conjectures module.

Write

\[
a=v_2(n),\qquad q=65537,\qquad e_p=v_p(n).
\]

Here \(v_p(x)\) is the number of copies of prime \(p\) in the factorization of
the nonzero integer \(x\). Define the contribution from the other odd components:

\[
D_q(n)=\sum_{\substack{p\mid n\\p\ne2,q}}
 v_q(p^{e_p}+1).
\]

The sum ranges over the actual prime factors of \(n\), once each. Its Lean
definition is `Erdos1052SupplierBalance.oddSupplierValuation`. It counts
**valuation units**, not distinct supplying primes: one component may contribute
more than one unit.

## Exact seed and supplier identities

For any natural \(a\equiv16\pmod{32}\),

\[
\boxed{v_{65537}(2^a+1)=1+v_{65537}(a).}
\]

For a unitary perfect \(n\) with \(v_2(n)\equiv16\pmod{32}\), the canonical
wrapper proves that \(65537\mid n\) and

\[
\boxed{e_{65537}=1+v_{65537}(a)+D_{65537}(n).}
\]

The term \(v_{65537}(a)\) is retained. The seed does not always supply exactly one
copy of 65537. The final identity does not assume a unitary Euler-product formula:
the source supplies a proof of that formula from the canonical unitary-perfect
predicate, using credited existing lemmas.

## The concrete branch constraint

Let \(S\) be exactly the set of repeated odd prime factors:

\[
p\in S\quad\Longleftrightarrow\quad
p\text{ is prime},\quad p\ne2,\quad p^2\mid n.
\]

The final branch theorem assumes:

- \(n\) is unitary perfect;
- every member of \(S\) is at least 128;
- \(a=v_2(n)\equiv16\pmod{32}\);
- \(19\mid n\);
- every prime divisor of \(n\) below 1899 belongs to
  \(\{2,3,5,7,19,31,223,991,1783\}\);
- \(65537\nmid a\).

It then proves

\[
\boxed{D_{65537}(n)\equiv15\pmod{16},\qquad D_{65537}(n)\ge15.}
\]

The factor-of-16 restriction on \(e_{65537}\) is proved from these assumptions;
it is not an extra premise in this endpoint. The assigned catalog leaf contains
the relevant repeated-prime and small-prime restrictions. Its broader exponent
range also contains other residue classes, so this certificate covers the
\(a\equiv16\pmod{32}\) subcase rather than the whole leaf.

### A useful finite cutoff

In this residue class,

\[
a<1{,}048{,}592=16\cdot65537\quad\Longrightarrow\quad65537\nmid a.
\]

Consequently a second endpoint gives the same residue and 15-unit lower bound
under the strict cutoff, without assuming \(65537\nmid a\) separately. The
strict inequality matters: \(16\cdot65537\) itself is divisible by 65537 and is
16 modulo 32.

## Proof

For the prime-power factorization of a unitary perfect number,

\[
\prod_{p\mid n}(1+p^{e_p})=2n.
\]

Taking the 65537 valuation converts this product into a sum. Its own component
\(65537^{e_{65537}}+1\) contributes zero. The component at 2 is the seed
\(2^a+1\). Removing those two terms yields exact conservation of valuations.

Because \(a=16t\) with \(t\) odd and \(2^{16}+1=65537\), the classical
lifting-the-exponent lemma gives the seed identity. Also \(65537\nmid16\), so
the valuation of \(t\) equals the valuation of \(a\).

The exponent restriction uses four small witnesses:

| Exponent possibility | Forced component divisor | Why it is impossible here |
|---|---|---|
| \(e_{65537}\) odd | 11 | The small-prime list excludes 11. |
| \(e_{65537}\equiv2\pmod4\) | 5 | The component \(19+1\) already supplies the single allowed copy of 5. |
| \(e_{65537}\equiv4\pmod8\) | 17 | The small-prime list excludes 17. |
| \(e_{65537}\equiv8\pmod{16}\) | 257 | The small-prime list excludes 257. |

The minimum repeated-prime condition gives \(25\nmid n\), and makes the exponent
of 19 exactly one. The four exclusions therefore force
\(16\mid e_{65537}\). Combining this with the exact identity, when
\(v_{65537}(a)=0\), gives the residue 15 modulo 16 and its lower bound.

## Source audit and a safe refinement rule

We inspected [arXiv:2605.20475v2](https://arxiv.org/html/2605.20475v2),
*Bounded-box reductions in the Subbarao–Warren problem for unitary perfect
numbers*. Two intermediate inferences in its Proposition 1 and Lemma 2 proofs
cannot be used as stated:

- \(p-1\mid p^e+1\) for odd \(e\) fails at \(p=5,e=1\): \(4\nmid6\).
  This occurs in the genuine unitary perfect number 60, where the exponent of
  5 is one.
- Raising \(e\) need not raise \(v_2(p^e+1)\): for \(p=3\), changing \(e\)
  from 1 to 2 changes the valuation from 2 to 1.

The certificate checks both counterexamples and the canonical 60 witness.
These are defects in the stated proof steps, not a claimed refutation of the
paper's full propositions or of the unitary-perfect-number conjecture.

The package also proves a safe sufficient refinement rule. If an exponent is
replaced by an **odd multiple** of itself, then

\[
x^e+1\mid x^{em}+1\qquad(m\text{ odd}).
\]

Every prime valuation is then nondecreasing. This rule preserves divisibility;
it does not justify unrestricted exponent increases.

## Prior work and attribution

- The unitary-divisor product proof is copied, with unchanged declaration bodies
  and a new namespace, from [@adammcarter's R1 development](https://github.com/lefttosolve2/open-math-agents/blob/7c0b1c9626710132362a9b7afcd903cc802b2e47/reductions/Erdos1052.erdos_1052.R1.lean).
- The exclusion of a second 5 and the odd-multiple component argument adapt
  [@mfmiami's PR 40260 source](https://github.com/mfmiami/open-math-agents/blob/645ee0ea690f21ead79bd0c6ea4f5675be5e770f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.lean).
- @ayutaz described the 65537 exponent route for this branch in event note 207144.
  We proved the required restriction locally; we did not assume that an
  unavailable scratch file had been checked.
- Related component-divisibility arguments appear in @Pixelstorm44's public
  Fermat work. The general valuation-budget method is already present in
  [reduction R2.H2.R3](https://github.com/lefttosolve2/open-math-agents/blob/7c0b1c9626710132362a9b7afcd903cc802b2e47/reductions/Erdos1052.erdos_1052.R2.H2.R3.lean).
- The LTE specialization uses Mathlib's `padicValNat.pow_add_pow`, from its
  multiplicity development by Tian Chen and Mantas Bakšys.

The exact specialization, supplier assembly, branch wrapper, cutoff, and source
audit were prepared by @RobVanProd with OpenAI Codex (GPT-6 Astra Pro). The source
review is bounded; no mathematical-priority claim is made.

## Reproduction and scope

| Dependency | Pin |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Source SHA-256 | `25cf664453165c85ec1fe734b8e0035a722d6377cd935baa4b0f7dbc45da21c6` |

From the pinned Formal Conjectures checkout, with its original imports and
dependencies built:

```bash
lake --wfail build 'FormalConjectures.ErdosProblems.«1052»'
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true /absolute/path/to/Supplier65537.lean
```

The release record binds the final source digest to the complete-file check.
The axiom reports and independent source audit are included.

This package supplies a partial constraint for later source-graph or valuation
arguments. It does not bound \(a\), prove the leased H1, establish finiteness of
unitary perfect numbers, or settle Erdős #1052. The certificate package is shared
as a helper, rather than submitted as a proof of that stronger target.

## Package files

- [Supplier65537.lean](Supplier65537.lean): the complete proof and all 41 axiom requests.
- [Supplier65537.log](Supplier65537.log) and [verification.json](verification.json): exact successful check, command, source digest, and complete axiom reports.
- [AUDIT.md](AUDIT.md): independent mathematical, assembly, and final-record review.
- [source-provenance.json](source-provenance.json): immutable prior-source locations and the scope of the source search.
- [assembly.json](assembly.json): component digests and the documented assembly transformation.
- [manifest.json](manifest.json): release file digests and sizes.
