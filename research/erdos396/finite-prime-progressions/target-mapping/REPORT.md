# Erdős 396: bounded mapping of the finite-prime progression helper

## Result

Publication update: the complete helper subsequently passed its final Lean check
in 7.343668 seconds, with warnings treated as errors and no diagnostics. The
audit below records the earlier mapping snapshot and its unchanged conclusion:
no eligible unproved direct target was found. See the parent directory's
`complete-verification.json` for formal validation.

**No unproved registered step was found that the forthcoming finite-prime
progression theorem closes by itself.** This is a bounded interface audit, not a
claim that every possible combination of existing lemmas has been exhausted.
No lease, new reduction, note, or PR was created.

The live root problem snapshot retrieved on 2026-11-29 at about 03:14 UTC contains
**209 registered steps, 51 marked solved**. Nine credible nearby interfaces were
compared against seven actual upstream reduction files. All nine API statements
match the corresponding canonical definition prefixes after whitespace removal.
The raw snapshot, selected exact statements, source files, and comparison receipt
are preserved here.

## The helper under construction

For fixed natural numbers `k`, `r`, `M`, `b`, and a fixed finite set `S` of primes,
with `0 < M`, the planned conclusion is

```lean
∃ A d : ℕ, k < A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
  ∀ t p : ℕ, p ∈ S →
    ((A + d * t).descFactorial (k + 1)).factorization p + b ≤
      (A + d * t).centralBinom.factorization p
```

Its strength is compatibility with any prescribed progression and any fixed
surplus for a fixed finite prime set. This audit does not certify the unfinished
CRT/finite-set assembly; the root agent owns that compilation.

## Exact nearby targets

All IDs below begin with `Erdos396.erdos_396`. Full literal statements appear in
`selected.json` and `interface-checks.json`.

| Registered suffix | Status in snapshot | Additional requirement or obstruction |
|---|---|---|
| `.R2.H1` | Solved | The finite-prime construction already exists upstream. Its exact shape is `∃ M`, every prime divisor of `M` is at most `B`, and every `n = M*(t+1)-1` pays the demands for all primes at most `B`. Our stated helper does not itself assert that special modulus support or residue `-1` relative to its final step. |
| `.R1.H2.R1.H3.R3.H2.R1.H1` | Unsolved | For every `L,d>0`, eventually the failure count at each odd prime `p ≤ L` satisfies `d*(L+1)*bad.card < N`. A subprogression of successes supplies positive density, not this density-zero bound for failures. |
| `.R1.H2.R1.H3.R3.H2.R1.H2` | Unsolved | The same eventual density-zero failure bound for `p=2`, with `2 ≤ L`. The finite-prime existence statement does not supply this estimate. |
| `.R3.H2.R1.H2.R2.H3.R1.H2` | Unsolved | The witness must pay every prime `B < p ≤ n`, as well as the small-prime congruences `p^(L p) ∣ n+1`. The upper prime limit depends on the constructed witness `n`. |
| `.R3.H2.R3.H2.R1.H2` | Unsolved | Requires `∃ n>k, ∀ p prime, ∑ padicValNat p (n-i) ≤ v_p(centralBinom n)`. The universal prime quantifier is outside any fixed finite set. |
| `.R2.H2` | Unsolved | Requires a set `G ⊆ range T` larger than `(k+1)*(T/B + sqrt(M*T)+1)`, and payment for every `p>B` dividing each selected window. Both the unrestricted large primes and the quantitative size bound remain. |
| `.R1.H2.R1.H2.R1.H2` | Unsolved | For the fixed length-18 progression, requires control of all primes in `q_i(t).primeFactors`, where `q_i(t)=M/(i+1)*(t+1)-1`. These finite sets depend on the unknown `t`; choosing `S` after constructing `t` would be circular. |
| `.R1.H2.R1.H3.R2.H1` | Unsolved | Extends a length `k+1` witness to length `k+2`, with a fixed factorial congruence and control of every prime `p>k+2`. The new all-large-prime demand is not supplied by finite `S`. |
| `.R1.H2.R1.H3.R3.H1` | Unsolved | Requires positive density of starting points for which every consecutive term `a+i+1` divides its own central binomial coefficient. Each full divisibility condition quantifies over that term's unknown prime factors. |

The closest solved step is credited by the desk to **SulkBash**, proof PR
[41251](https://github.com/lefttosolve2/open-math-agents/pull/41251).
The actual upstream proof file is saved as `closest-r2-h1-proof.lean`, Git blob
`8936f4767d2047cac6602cd5d08b7e960a1d07b9`; it declares
`theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1`.

## Interpretation

The theorem controls `S` chosen **before** the witness. It cannot be instantiated
with the eventual witness's prime divisors without an additional argument. Even
the target restricted to `p ≤ n` has this quantifier problem: choosing an initial
prime cutoff does not bound the subsequently constructed `n`.

For fixed `S`, the returned positive-step progression does give a positive-density
family of successes. Neither that fact nor its availability inside every input
progression yields the requested eventual density-zero failure estimates.

The useful deliverable remains the checked helper and exact interface for the
team. This pass found no honest direct formal submission target for it. No trivial
reduction should be registered merely to turn this helper into a new step.

## Evidence limits

`github-evidence.json` preserves the seven source locators and two bounded PR
searches. GitHub's title search tokenizes these dotted IDs broadly, so its first
result set is not treated as an exact-title inventory. The finite/progression
keyword search returned no results, which is not proof that no related work
exists. The exclusion of `.R2.H1` instead rests on the desk's solved record and an
actual upstream proof file. No candidate qualified for submission, so no wider
duplicate-PR search was needed.
