# Finite progression counting for Erdős #142

This package proves an explicit finite counting inequality for the canonical
progression-free extremum used in Erdős #142. Its corollary counts
quadratically many progressions when the density is at least twice a finite
progression-free threshold. The progression length stays fixed while the
ambient interval grows.

**Verified:** the complete 523-line single-file certificate passed Lean 4.33.1
on 28 November 2026, with exit code 0 and no warnings. All 15 audited declarations
depend only on `propext`, `Classical.choice`, and `Quot.sound`. The final concrete
theorems prove the window inequality and supply it to both quadratic corollaries.

Source SHA-256:
```text
d766e6fd1aef9751f995ca618d94a27f5185063fa00be24244c424ef0febb5a8
```

## Definitions and statements

Let

\[
r_k(M)=\max\{|S|:S\subseteq\{1,\ldots,M\},\ S\text{ contains no nontrivial }k\text{-AP}\}.
\]

The Lean source uses `Set.IsAPOfLengthFree.maxCard` directly. Its local abbreviation
`r` is the same function as `Erdos142.r` at the pinned Formal Conjectures commit.
It does not replace the catalog's maximum by a different extremal quantity.

For a finite natural-number set \(A\), define

\[
C_k(A)=\#\{(a,d):d>0,\ a,a+d,\ldots,a+(k-1)d\in A\},
\qquad T_k(M)=C_k(\{1,\ldots,M\}).
\]

These counts encode each increasing progression by its first term and positive
common difference. They exclude constant progressions and do not count the
reverse orientation again. The source proves completeness of this finite
enumerator for \(k\ge2\); the public supersaturation statements assume \(k\ge3\).

### The finite window inequality

For \(k\ge3\), \(M\ge k\), \(D\ge1\), and \(A\subseteq\{1,\ldots,N\}\),

\[
\boxed{
MD|A|\le r_k(M)\left(DN+\frac{(M-1)D(D+1)}2\right)
+T_k(M)C_k(A).
}
\]

The bound allows \(N=0\) and the empty set. The Lean theorem is slightly more
general: it needs only \(k\ge3\) and \(A\subseteq\{1,\ldots,N\}\), and also
allows arbitrary natural \(M,D\), including zero. Division in its statement is
natural-number division; the displayed numerator is always even.

### An explicit quadratic consequence

Suppose in addition that

\[
N\ge2(M-1),\qquad 2r_k(M)N\le M|A|.
\]

The density premise is precisely
\(|A|/N\ge2r_k(M)/M\), since these hypotheses imply \(M,N>0\).
Then

\[
r_k(M)N^2\le8(M-1)T_k(M)C_k(A),
\]

and the elementary bounds \(1\le r_k(M)\) and \(T_k(M)\le M^2\) give

\[
\boxed{N^2\le8M^3C_k(A).}
\]

For fixed \(k\) and \(M\), the last statement is a quadratic lower bound
\(C_k(A)\ge N^2/(8M^3)\). To apply it at density \(\alpha\), it is enough to
supply a finite \(M\ge k\) with \(r_k(M)/M\le\alpha/2\).

The package does not establish the existence of such an \(M\) for each positive
\(\alpha\). It does not prove a new asymptotic formula, improve a known extremal
rate, or solve the main Erdős #142 question. The factor-two density premise is
part of this corollary; the checked arithmetic is not presented as a theorem
for every arbitrarily small positive density gap.

The main public declarations are in namespace `Erdos142Supersaturation`:

| Declaration | Meaning |
|---|---|
| `mem_apPairs_iff` | The finite enumerator is exactly the positive-step AP predicate for \(k\ge2\). |
| `card_le_maxCard_add_apCount` | Deleting AP starts gives \(|S|\le r_k(M)+C_k(S)\). |
| `window_ap_count_le` | Actual APs and internal patterns bound all window/AP incidences. |
| `padded_window_bound` | The full finite counting inequality, proved without a counting hypothesis. |
| `quadratic_supersaturation_sharp` | The concrete bound retaining \(r_k(M)\) and \(T_k(M)\). |
| `quadratic_supersaturation` | The concrete bound \(N^2\le8M^3C_k(A)\). |

## Proof structure

1. **Delete progression starts.** For any \(S\subseteq\{1,\ldots,M\}\), delete the
   starting point of every progression in \(S\). The remaining set is AP-free,
   and the number of deleted points is at most \(C_k(S)\). Hence
   \(|S|\le r_k(M)+C_k(S)\). Overlapping progressions cause no difficulty.

2. **Count occupied window positions.** For every step \(d=1,\ldots,D\), take all
   length-\(M\) progression windows with integer starts
   \(1-(M-1)d\le a\le N\). Only points lying in \(A\) count toward occupancy.
   There are \(N+(M-1)d\) such windows, and every point of \(A\) belongs to exactly
   \(M\) of them. Thus total occupancy is \(MD|A|\).

3. **Control repeated counting of APs.** An AP inside a window has an internal
   first index and a positive internal step. For a fixed actual AP and a fixed
   internal pattern, its window step and start are uniquely determined.
   Consequently each actual AP appears in at most \(T_k(M)\) windows.

4. **Choose the step range.** Set \(D=\lfloor N/(2(M-1))\rfloor\). The lower bound
   on \(N\) makes \(D\ge1\). The density premise and finite window inequality
   yield the displayed quadratic bounds, with rounding handled in \(\mathbb N\).

The implementation translates all window coordinates by \(L=(M-1)D\) to keep
them nonnegative. It uses an explicit guard when subtracting \(L\), so truncated
natural subtraction cannot create spurious occupied positions. This translation
does not alter the padded window family or its incidence counts.

## Prior work and credit

The existence-to-many-progressions counting method is classical. We make no
mathematical-priority claim for this inequality or its ingredients.

- P. Varnavides, *On Certain Sets of Positive Density*, Journal of the London
  Mathematical Society **34** (1959), 358–360,
  [DOI: 10.1112/jlms/s1-34.3.358](https://doi.org/10.1112/jlms/s1-34.3.358).
  The original result concerns three-term progressions.
- Ben Green and Terence Tao, *The primes contain arbitrarily long arithmetic
  progressions*, [Proposition 2.3 and its following remark](https://arxiv.org/html/math/0404188v6#S2).
  This states a general-length counting form and credits Varnavides's averaging
  argument.
- David Conlon, Jacob Fox, and Yufei Zhao, *A Relative Szemerédi Theorem*,
  [Theorem 2.1](https://www.its.caltech.edu/~dconlon/relative-szemeredi.pdf).
  This gives a general-length normalized counting statement. Its cyclic weighted
  formulation is prior art for the counting principle, not a source for the
  exact constants in the finite interval inequality here.
- The unchanged `apFree_iff` and `card_le_r` bridge proofs come from
  [@mucoucah's lower.R3 reduction](https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean).
- Related event notes 69891 and 70085 by @MattGaiser describe finite-group
  orbit/deletion arguments. The bounded overlap review found no source URL in
  those notes; it therefore does not settle exact code overlap.
- Deldor14's reviewed occupancy and density-transfer helpers concern AP-free
  sets and other window constructions. The source review is recorded separately
  in `prior-work-review.md`.

The remaining definitions, proof assembly, arithmetic, and release were prepared
by @RobVanProd with OpenAI Codex (GPT-6 Astra Pro).

## Reproduction

The environment pins are:

| Dependency | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

From a Formal Conjectures checkout at the stated revision, with its dependencies
and Mathlib cache present, run:

```bash
lake env lean /absolute/path/to/Supersaturation.lean
```

`Supersaturation.lean` is a single file. The final declarations print their axiom
dependencies. The release's `verification.json` and `lean-check.log` record the
exact command, source digest, result, warnings, and axiom reports.

An independent bounded checker can be run with:

```bash
python3 /absolute/path/to/check_padded_windows.py
```

The saved run checked 90,024 global inequalities, 1,988 local deletion cases, and
880 incidence parameter cases. It enumerated \(k=2,\ldots,5\), \(M=k,\ldots,8\),
\(N=0,\ldots,9\), and \(D=1,\ldots,4\), with every subset of each ambient interval.
Those computations corroborate the mathematics on finite cases; the universal
certificate is the Lean proof.

## Event status

This is an ancillary certificate package for the Erdős #142 event. It is separate
from the previously assigned H2 quantitative-bound leaf, whose existing external
proof and local bridge were already recorded by the team. It is not a proof
submission for that leaf or for the main asymptotic question.
