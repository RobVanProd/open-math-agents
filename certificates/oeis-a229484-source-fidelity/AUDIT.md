# Independent source audit: OEIS A229484

Reviewed on 28 November 2026 by a separate Codex agent from the original companion author. This audit concerns the exact statement and its boundary cases. It does not prove that the admissible set is infinite.

## Sources and domains

The retained [OEIS A229484](https://oeis.org/A229484) text identifies itself as revision 6, dated 5 November 2025. Its title requires

\[
\frac{2^m}{m+1}<\binom{m}{k}\le\frac{2^m}{m},\qquad k<m/2.
\]

The data nevertheless begin with \((2,1)\), and the Mathematica program starts its search at \(\lfloor m/2\rfloor\). The strict title and the data therefore differ at a boundary; the formal statement follows the literal title and reports the discrepancy.

Zhi-Hong Sun's [*Inequalities for binomial coefficients*, arXiv:1310.0353v2](https://arxiv.org/pdf/1310.0353v2) defines \(\mathbb N\) as the positive integers on page 2. Conjecture 2.1 on page 9 uses the same interval with \(k\le n/2\), and explicitly lists \((2,1)\) and \((4,1)\) among its examples. The conjecture has no additional \(n\ge6\) hypothesis: that restriction belongs to the preceding Theorem 2.5. The separate definition of \(f(n)\) likewise does not restrict Conjecture 2.1's domain. Renaming the paper's \(n\) to \(m\) changes nothing.

## Formal correspondence

The pending statement's natural inequalities are exactly

```lean
2 ^ m < (m + 1) * Nat.choose m k ∧
m * Nat.choose m k ≤ 2 ^ m
```

For \(m>0\), multiplying the rational inequalities by the positive denominators \(m+1\) and \(m\) preserves both directions and the strict lower/non-strict upper choices. The certificate's `intervalCondition_iff_rational` proves this correspondence over `ℚ`; neither the statement nor that bridge uses truncated natural-number division. `strict_half_iff_rational` proves the conversion of the OEIS condition to `2 * k < m`. `infinitude_iff_exact_statement` has the identical set expression used in the pending statement.

The added `intervalCondition_pos` proves that the interval condition itself forces both \(m>0\) and \(k>0\). Indeed, \(k=0\) would require \(2^m<m+1\), contrary to \(m<2^m\); if \(m=0<k\), the binomial coefficient is zero and the strict lower inequality fails. Thus Lean's natural-number type adds no zero-index pairs. `paperPairs_iff_rational` now explicitly includes both positive-domain conditions, the non-strict half-row condition, and the two rational inequalities. This closes the only domain correspondence that the original companion had left implicit.

## Exact boundary difference

If an admissible paper pair fails the strict half-row condition, it has \(m=2k\). The certificate's `central_boundary` proves that the interval then forces \(k=1\). For \(k\ge4\), Mathlib's `Nat.four_pow_lt_mul_centralBinom` contradicts the interval's upper bound; the four smaller values are checked directly. The pair \((2,1)\) satisfies the interval and the non-strict condition, but fails the strict condition. Consequently,

\[
P_{\le}=P_{<}\cup\{(2,1)\}.
\]

`paperPairs_eq_insert` proves that exact equality, and `infinitude_equivalent` proves that inserting this single pair cannot change infinitude. No other boundary pair, positive-domain restriction, or inherited hypothesis was found. The result establishes equivalence of the two infinitude questions, not either conjecture itself.

## Evidence and scope

The final source and its axiom audit are recorded in `verification.json` and `lean-check.log`. No pending statement was edited. The source records inspected for this audit have these SHA-256 hashes:

| Record | SHA-256 |
| --- | --- |
| OEIS revision 6 text | `a9d083e4585b164d88df2ef4f0866348a147651081ba85c2dfd989981f411bd3` |
| Sun arXiv v2 PDF | `48eb02950b99b63be4b7fdcbb2a3f77bcc1a05541c1465ef2d0dd1a3044fb0f6` |
| Pending `oeis-a229484.lean` statement | `b64552fdcfb838ffffa60f0e607cf50c1ae2680cd784e94a75a15b922dffcc25` |

The OEIS text is credited to the OEIS Foundation under CC BY-SA 4.0. The conjecture and binomial inequalities are attributed to Zhi-Hong Sun; this note makes no separate license claim for the paper.
