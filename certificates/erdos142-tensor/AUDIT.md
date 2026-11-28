# Exact-file audit: TensorProduct.lean

**Conclusion: publishable as a classical formal helper, with the overlap and
scope stated below. No substantive mathematical or target defect was found.**
This is not a novelty, numerical-record, or improved-asymptotic claim.

## Verified artifact and evidence

The reviewed file's SHA-256 is exactly
`6aaadcb1d8a8b435818402cde6927190a891eb39eeb63667c98d01d35c0fa69e`.
It matches `TensorProduct.verification.json`. The recorded command uses Lean
4.33.1 with warnings treated as errors, and records exit code 0 in 5.207 seconds.
`TensorProduct.log` contains the corresponding five axiom reports and no errors
or warnings. Each report lists only `propext`, `Classical.choice`, and
`Quot.sound`.

The checked endpoints are `constant_of_midpoints`, `digitProduct_spec`,
`maxCard_product`, `seed4_product_spec`, and
`thirty_six_le_maxCard_four_113`. Their transitive dependencies cover the signed
affine lemma, the maximizer bridge, the generic-base bound, and the finite seed.
The source contains no `sorry`, `admit`, `unsafe`, `native_decide`, or new axiom
declaration. The finite computations use ordinary kernel-checked proofs.

The actual local checkout heads match the recorded pins:

- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.

This audit inspected the exact source, definitions, source comparisons, and
existing verification record. It did not rerun Lean or edit the proof source.

## Canonical target and hypotheses

The local abbreviation `r` is exactly
`Set.IsAPOfLengthFree.maxCard`, the same abbreviation used by canonical
`Erdos142.r` at the pinned revision. The underlying definition takes the
supremum of cardinalities of finite k-AP-free subsets of `Finset.Icc 1 N`.
The final `maxCard_product` theorem explicitly names that canonical definition
on both sides. No answer placeholder or substituted extremal function appears.

The main statement is precisely

\[
r_k(m)r_k(n)\le r_k((2m-1)(n-1)+m)
\]

under `k ≥ 3`, `m > 0`, and `n > 0`. The more general construction assumes
`2*(m-1) < b` and uses the actual enclosing interval
`[1,b*(n-1)+m]`. Both alphabets are k-AP-free; no 3-AP-free assumption is
silently retained. The result does not require a prime radix or an assumed
product-count identity.

## Construction and boundary review

The image map is `a + b*(c-1)` for `a ∈ A`, `c ∈ B`. Membership in the
one-based intervals ensures that each subtraction is safe. The radix condition
implies `b > 0` and `m ≤ b`; subtracting one from the image and taking quotient
and remainder recovers both coordinates. This proves injectivity and hence
the exact cardinality `A.card * B.card`.

For a hypothetical positive-step progression in the image, every low digit
lies in `[0,m-1]`. Its two adjacent-digit sums are both below `b`, so their
congruence modulo `b` is an equality of natural numbers. The proof obtains
zero second differences at every applicable index. It then treats the signed
slope over the integers: a positive slope contradicts the low alphabet's
k-freeness, and a negative slope gives a positive-step progression after the
index reversal `k-1-i`. The low sequence must therefore be constant.

Constant low digits force the original positive step to be divisible by `b`.
The quotient is positive, and the high digits form a forbidden k-AP in the
other alphabet. This checks the essential signed-step and carry issues.

The cases `m=1` and `n=1` satisfy the proof's guards and produce the expected
interval lengths. At `m=1`, the specialized radix is 1, not 0. No assertion is
made for the excluded zero-length inputs.

The seed `{1,2,4,5,7,8}` is checked as 4-AP-free and has six elements. The
product with radix 15 gives exactly 36 points in `[1,113]`, proving only
`36 ≤ maxCard 4 113`. Neither optimality nor a record is asserted. The seed
contains 3-APs, such as `{1,4,7}`, so this example uses the genuine same-k
feature rather than accidentally relying on a 3-AP-free alphabet.

## Attribution and overlap

The three bridge helpers `apFree_iff`, `exists_maximizer`, and `card_le_r`
match the saved R3 source declaration text exactly. The proof credits
@mucoucah and pins upstream commit
`34b452fada8ed7cfc76cde31d4e97527a191e454`.

The quotient/remainder and modular argument credits
[Deldor14's LocalGrowth.lean](https://github.com/Deldor14/open-math-agents/blob/be72a34b5211672f77062f30af15ef9b9d73ef20/research/erdos142-parity/LocalGrowth.lean).
The saved source's `digit_product` has a 3-free low factor, a k-free high
factor, and enclosing length `b*N`. The new declaration permits k-free
alphabets in both factors and records the actual span. This accurately
describes the difference from that inspected declaration; it is not evidence
that the general mathematical construction is new.

There is also important overlap with Connor Anderson's prior cyclic-transfer
work. Saved lower-board note 185971 links
[commit 410b63617430fabb2abfd802700a79294748e4f3](https://github.com/connoranderson/open-math-agents/tree/410b63617430fabb2abfd802700a79294748e4f3/research/erdos-142/seven/cyclic)
and states an arbitrary-radix transfer for residue supports avoiding all
nonzero-step cyclic k-progressions. For a no-carry low alphabet as here, the
midpoint and reversal argument supplies precisely such a sufficient condition
for cyclic safety. The product is therefore closely related to that more
general transfer principle. The Connor comparison here uses the saved board
statement; this audit did not independently recompile or re-audit his source.

Include this overlap in the public package's README or plan, or retain this
audit alongside the proof. Do not describe same-k digit transfer as previously
unformalized. The construction can be iterated at fixed k on growing intervals,
but it does not resolve Erdős 142's unknown asymptotic behavior.
