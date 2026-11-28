# A same-length no-carry product for Erdős #142

Status: the complete source has passed the restored pinned Lean environment, including the signed-step lemma, canonical product bound, and finite example. The final exact source digest and command are recorded in `TensorProduct.verification.json`. No mathematical novelty claim is made.

## Target and exact span

Let `r := Set.IsAPOfLengthFree.maxCard`, exactly the definition underlying `Erdos142.r` at Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

For `k ≥ 3`, `m,n > 0`, and an integer base `b > 2(m-1)`, the target is

\[
r_k(m)r_k(n)\le r_k\bigl(b(n-1)+m\bigr).
\]

In particular, taking `b=2m-1` gives

\[
\boxed{r_k(m)r_k(n)\le r_k\bigl((2m-1)(n-1)+m\bigr).}
\]

For positive n the final argument also equals `(2m-1)n-m+1`. The first form avoids a long truncated subtraction in the Lean statement. The cases m=1 or n=1 are valid: the construction reduces to the other factor, with no division by zero.

## Explicit construction and proof

Take k-AP-free sets `A ⊆ {1,…,m}` and `B ⊆ {1,…,n}`. Define

\[
C=\{a+b(c-1):a\in A,\ c\in B\}.
\]

Here b is the base, while c ranges over the high-coordinate alphabet B. Since `b ≥ m`, the representations are unique: subtract one and read quotient and remainder in base b. Thus `|C|=|A||B|`, and every element lies between 1 and `m+b(n-1)`. This is the exact enclosing span furnished by the construction.

Suppose `x_i=x_0+i d`, `0≤i<k`, is a nonconstant progression in C, with d>0. Write its unique low digits as

\[
u_i=(x_i-1)\bmod b\in\{0,\ldots,m-1\}.
\]

Every consecutive midpoint identity gives

\[
u_i+u_{i+2}\equiv2u_{i+1}\pmod b.
\]

Both sides lie between 0 and `2m-2`, strictly below b, so they are equal as ordinary integers. Consequently the sequence of positive low coordinates `u_i+1∈A` has zero second differences.

**Signed-step point:** a finite sequence with zero second differences has the form

\[
v_i=v_0+i(v_1-v_0)
\]

over the integers. A positive slope gives a forbidden k-AP in A. A negative slope gives a forbidden increasing k-AP after reversing the indices, starting at `v_(k-1)` with positive step `v_0-v_1`. Therefore the slope is zero, and all low digits agree. This reversal is essential: one must not silently assume that low digits increase with the encoded integers.

The equality of the first two low digits implies `b∣d`. Write `d=be`; because d>0, e>0. The quotient coordinates then form the k-AP

\[
\left\lfloor\frac{x_0-1}{b}\right\rfloor+1+i e
\]

inside B, a contradiction. Thus C is k-AP-free. Choosing actual extremizers A and B and applying the canonical `card_le_r` bridge proves the target.

## Lean decomposition

1. Copy `apFree_iff`, `exists_maximizer`, and `card_le_r` unchanged from @mucoucah's lower.R3 reduction, with its exact source pin and attribution. They connect the canonical set-based definition to positive-step progressions and finite witnesses.
2. Prove `affine_of_midpoints` for `v : ℕ → ℕ` on the first k indices, using strong induction after casting to `ℤ`.
3. Prove `constant_of_midpoints` for a k-AP-free alphabet. Split on the sign of `v 1-v 0`; the decreasing case reverses `k-1-i` and uses the positive natural step `v 0-v 1`.
4. Define `digitProduct b A B` by the displayed finite image. Prove its quotient/remainder decoding, exact cardinality, interval containment, and AP-freeness under the no-carry bound.
5. Apply the construction to canonical extremizers and specialize to base `2m-1`.

No imported answer placeholder, weakened extremal definition, new axiom, or external evaluator is needed. The main implementation risk is the signed-step conversion; the mathematical argument covers both signs explicitly.

## Closest inspected prior formalization

The public source inspected is Deldor14's [`LocalGrowth.lean` at commit be72a34b5211672f77062f30af15ef9b9d73ef20](https://github.com/Deldor14/open-math-agents/blob/be72a34b5211672f77062f30af15ef9b9d73ef20/research/erdos142-parity/LocalGrowth.lean), retained locally during the source review as `prior-LocalGrowth.lean`. Its `digit_product` states

```lean
maxCard k N * maxCard 3 m ≤ maxCard k (b * N)
```

under `k≥3`, `m>0`, and `2*(m-1)<b`. It uses the first three low coordinates and a 3-AP-free low alphabet. The proposed helper permits a k-AP-free alphabet in both factors and records the exact span. The modular construction is standard; the documented distinction concerns that inspected declaration, not an assertion that the general mathematical result is new or absent from every other source.

Mathlib's Behrend file already supplies its no-carry digit map and the sphere construction for 3-AP-free sets. We are not redoing Behrend or claiming a better asymptotic lower bound.

## Checked finite demonstration

The seed `A={1,2,4,5,7,8}` has six elements. Every 4-AP fitting in `[1,8]` has step 1 or 2, and each such progression contains 3 or 6; hence A is 4-AP-free. Using A in both factors with base 15 gives 36 points in `[1,113]`.

The finite seed proof and product specialization have passed Lean; `thirty_six_le_maxCard_four_113` proves the resulting lower bound for the canonical extremum. This does not require proving that the seed is an extremizer. A repeated product gives constructions on unbounded intervals at fixed k, but neither the construction nor its finite example resolves the unknown asymptotic formula in Erdős #142.

## Related broader cyclic transfer

Event note 185971 reports [Connor Anderson's arbitrary-radix transfer](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic) from cyclic-safe residue supports. The integer no-carry alphabet above gives a sufficient condition for that cyclic safety. This package should therefore be read as a checked specialization with an exact-span interface, not as a claim that same-length digit transfer was previously unformalized. The independent `AUDIT.md` records the overlap and the limits of the source comparison.
