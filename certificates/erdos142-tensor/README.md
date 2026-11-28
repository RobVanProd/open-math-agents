# A checked finite product construction for Erdős #142

This package proves a product inequality for sets of integers that avoid arithmetic progressions of a fixed length. It also gives an explicit 36-point set in `[1,113]` with no four-term arithmetic progression. The Lean certificate checks both results against the canonical Formal Conjectures definition underlying `Erdos142.r`.

The construction is standard. This package supplies a checked specialization and an exact-span API, with no claim of priority, a numerical record, or an improvement to known asymptotic bounds. It does not solve Erdős #142.

## Exact statements

Write `r_k(N)` for `Set.IsAPOfLengthFree.maxCard k N`: the greatest size of a subset of `{1,…,N}` containing no progression `a, a+d, …, a+(k−1)d` with positive integer step `d`. The local alias `Erdos142Tensor.r` is this exact definition, not a replacement extremal function. The certificate imports the canonical AP module directly; it does not import the conjecture's answer placeholder.

For integers `k ≥ 3`, `m > 0`, `n > 0`, and `b > 2(m−1)`, the general endpoint `maxCard_product_base` proves

\[
r_k(m)\,r_k(n)\le r_k\bigl(b(n-1)+m\bigr).
\]

Taking the least permitted integer base, `b = 2m−1`, gives the main theorem `maxCard_product`:

\[
\boxed{r_k(m)\,r_k(n)\le r_k\bigl((2m-1)(n-1)+m\bigr).}
\]

The endpoint is also `(2m−1)n−m+1`. The first expression is used in Lean to keep natural-number subtraction local to `n−1`. The cases `m = 1` and `n = 1` are included.

The more concrete theorem `digitProduct_spec` starts with any two `k`-AP-free sets `A ⊆ [1,m]` and `B ⊆ [1,n]`. It proves that

\[
C=\{x+b(y-1):x\in A,\ y\in B\}
\]

lies in `[1,b(n−1)+m]`, has exactly `|A||B|` elements, and is `k`-AP-free. All theorem names are in namespace `Erdos142Tensor`.

## Why the construction works

Quotient and remainder of an encoded point minus one recover its high and low coordinates. The encoding is therefore injective, which gives the exact cardinality.

Suppose a positive-step `k`-term progression lies in `C`. Its low residues lie between `0` and `m−1`. Each consecutive triple satisfies the midpoint equation modulo `b`. Both sides of that equation are at most `2(m−1) < b`, so equality modulo `b` is actual equality. Thus the low coordinates have zero second differences throughout all `k` terms.

The helper `affine_of_midpoints` expresses such a sequence as an affine function with an **integer** slope. A positive slope would give a forbidden `k`-term progression in `A`. For a negative slope, reversing the `k` indices gives a positive-step progression in `A`. The helper `constant_of_midpoints` consequently forces the low coordinates to be constant. The original step is then divisible by `b`, and division produces a positive-step `k`-term progression in `B`, a contradiction.

The reversal step matters: the low alphabet need only avoid progressions of length `k`. It need not avoid three-term progressions. The general finite-set theorem then yields the extremal inequality by choosing maximizers in the two finite intervals.

## An explicit four-term example

The checked seed is

\[
A=\{1,2,4,5,7,8\}\subseteq[1,8].
\]

It has six points and contains no four-term progression. Indeed, a four-term progression in `[1,8]` can have only step `1` or `2`, and every such progression hits one of the omitted points `3` and `6`. The source proves this finite claim with ordinary kernel-checked tactics.

The seed **does contain the three-term progression `1,4,7`**. This makes it a useful example of the same-length hypothesis in both factors.

With `b = 15` and `A = B`, theorem `seed4_product_spec` proves that the product is a 36-point, four-term-progression-free subset of `[1,113]`. It is the union of these six translates:

\[
A,\quad A+15,\quad A+45,\quad A+60,\quad A+90,\quad A+105.
\]

The final canonical endpoint is `thirty_six_le_maxCard_four_113`, proving `36 ≤ r_4(113)`. Neither optimality of the seed nor optimality of this bound is asserted. The product theorem can be applied repeatedly, but the package contains no separate asymptotic improvement theorem.

## Prior work and attribution

- The quotient/remainder and modular-divisibility proof adapts [Deldor14's `LocalGrowth.lean`](https://github.com/Deldor14/open-math-agents/blob/be72a34b5211672f77062f30af15ef9b9d73ef20/research/erdos142-parity/LocalGrowth.lean). Its inspected `digit_product` declaration proves `r_k(N) r_3(m) ≤ r_k(bN)` under the same spacing condition. Our comparison is with that exact declaration, not a claim that related stronger transfer results were absent.
- The bodies of `apFree_iff`, `exists_maximizer`, and `card_le_r` are copied unchanged from [@mucoucah's `lower.R3` reduction](https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean).
- [Connor Anderson's related cyclic work](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic), reported in event note 185971, includes a broader arbitrary-radix transfer from a cyclic-safe residue support. Our integer low alphabet, together with `b > 2(m−1)`, supplies sufficient cyclic safety by the signed-step argument above. This certificate is a checked specialization with a useful exact containing interval; it does not imply that same-length transfer was previously unformalized.

The remaining proof and this package were prepared for @RobVanProd with OpenAI Codex (GPT-6 Astra Pro).

## Verification and reproduction

The frozen source passed Lean on **28 November 2026, 21:33:27 UTC**, with exit code `0`, warnings treated as errors, and no warnings. The recorded run took `5.207` seconds.

| Component | Exact version or revision |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Source SHA-256 | `6aaadcb1d8a8b435818402cde6927190a891eb39eeb63667c98d01d35c0fa69e` |

All five printed endpoint audits—`constant_of_midpoints`, `digitProduct_spec`, `maxCard_product`, `seed4_product_spec`, and `thirty_six_le_maxCard_four_113`—report exactly:

```text
[propext, Classical.choice, Quot.sound]
```

To reproduce, use the pinned Formal Conjectures checkout and its pinned Mathlib dependency. Restore or build the imported dependencies. Run the following **from the Formal Conjectures project root**, replacing the certificate path with the absolute path to this package in the open-math-agents checkout:

```bash
lake --wfail build FormalConjecturesForMathlib.Combinatorics.AP.Basic
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true /absolute/path/to/open-math-agents/certificates/erdos142-tensor/TensorProduct.lean
```

The certificate is external to the Formal Conjectures checkout; running its command from the open-math-agents root would not supply the same Lean search path. A custom Elan installation may also require setting `ELAN_HOME` and using its `lake` executable, as recorded in the verification JSON.

Package files:

- `TensorProduct.lean`: the complete proof and endpoint axiom audits.
- `TensorProduct.log` and `TensorProduct.verification.json`: the final clean output, exact original command, pins, and source digest.
- `MathematicalPlan.md`: the detailed mathematical plan and source comparison.
- `seed-example-check.json`: a separate finite enumeration of the seed and product, supplied as a diagnostic. The Lean certificate is the proof.

- `AUDIT.md`: independent exact-file mathematical and attribution review.
- `manifest.json`: file sizes and SHA-256 digests for the release package.
