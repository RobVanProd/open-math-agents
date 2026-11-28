# Source fidelity for OEIS A229484

This companion proves that the proposed statement in [PR #36378](https://github.com/lefttosolve2/open-math-agents/pull/36378) faithfully represents the infinitude question despite a boundary difference between its two sources. It also checks the conversion from rational division to inequalities over natural numbers. **It does not prove the infinitude conjecture.**

## The source difference

[OEIS A229484](https://oeis.org/A229484), revision 6 dated 5 November 2025, uses the strict condition $k<m/2$. Zhi-Hong Sun's [Inequalities for binomial coefficients](https://arxiv.org/abs/1310.0353), version 2, Conjecture 2.1 on page 9, uses $k\le m/2$. Both use

$$
\frac{2^m}{m+1}<\binom{m}{k}\le\frac{2^m}{m}.
$$

The paper defines its integer domain to be positive. Its conjecture has no additional $m\ge6$ assumption: that hypothesis belongs to the preceding Theorem 2.5. The OEIS data and the paper both include $(2,1)$, which fails the strict title condition. The pending statement follows the literal strict OEIS title and discloses the discrepancy.

The source certificate proves the exact set equality

$$
P_{\le}=P_{<}\cup\{(2,1)\},
$$

where each set contains the pairs satisfying the displayed binomial interval and its indicated half-row condition. The pair $(2,1)$ is absent from $P_{<}$. Inserting one pair cannot change whether a set is infinite, so the two conjectures are equivalent.

## What Lean checks

[SourceFidelity.lean](SourceFidelity.lean) defines the interval condition as

```lean
2 ^ m < (m + 1) * Nat.choose m k ∧
m * Nat.choose m k ≤ 2 ^ m
```

The certificate proves that these inequalities are equivalent to the rational inequalities when $m>0$. It proves the strict half-row conversion as well. Its final exact-statement equivalence uses precisely the set appearing in the pending PR, including both inequality directions and both strictness choices.

The only possible central boundary pair has $m=2k$ and $k=1$. For $k\ge4$, the upper interval inequality contradicts Mathlib's bound `Nat.four_pow_lt_mul_centralBinom`. The four smaller cases are checked directly. This establishes `paperPairs_eq_insert`, and `infinitude_equivalent` follows from preservation of finiteness under insertion.

The explicit positive-domain bridge rules out zero indices and gives a rational formulation of the paper's pair set. Thus using Lean's natural numbers, which include zero, adds no pairs. These domain facts concern statement fidelity; they supply no infinitely many witnesses.

## Verification and review

The complete source passed Lean 4.33.1 with exit code 0 and no warnings. All seven audited endpoints use only subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The frozen source hash, successful command, environment pins, and axiom audit are in [verification.json](verification.json); the complete output is in [lean-check.log](lean-check.log). The independent source comparison is in [AUDIT.md](AUDIT.md).

The environment is Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. To reproduce in that environment, run `lake env lean /absolute/path/to/SourceFidelity.lean`.

The statement file remains separate: this companion is review evidence, not a replacement statement and not a catalog solution. The original strict statement already passed the project's statement checker; human source review remains a separate step.

Formalization: @RobVanProd, assisted by OpenAI Codex (GPT-6 Astra Pro). OEIS text is credited to the OEIS Foundation under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The binomial inequalities and conjecture are due to Zhi-Hong Sun.
