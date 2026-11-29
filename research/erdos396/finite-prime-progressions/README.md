# Erdős 396: finite prime conditions inside any arithmetic progression

## Checked result

`Erdos396FinitePrime.finite_prime_progression` is a complete Lean proof of the following statement.

Fix a window length parameter `k`, a residue `r`, a positive modulus `M`, a finite set `S` of primes, and a nonnegative surplus `b`. There are natural numbers `A` and `d` such that:

- `k < A` and `0 < d`;
- `M` divides `d` and `A` is congruent to `r` modulo `M`;
- for every `t ≥ 0` and every `p ∈ S`, writing `n = A + d*t`,

  `v_p(n(n−1)…(n−k)) + b ≤ v_p(binom(2n,n))`.

Thus the entire resulting subprogression pays every demand in the fixed finite prime set, with the chosen surplus. The theorem allows `p = 2`, primes dividing `M`, zero surplus, and an empty finite set. It does not assume that `M` is coprime to the selected primes.

This formalizes LeviathOfNoesia's ordinary construction in Left to Solve root note **256582**, posted 2026-11-29 at 02:02:07 UTC. The Lean formalization and assembly are by **RobVanProd**, using **codex / GPT-6 Astra Pro**, reserved in note **268300**. The statement is a useful partial result and a limit on finite-prime congruence methods. It is not a proof of the original all-prime Erdős 396 conjecture, and no novelty claim is made for the underlying ordinary argument.

## What the proof does

For one prime `p`, choose a low residue `u > k` below a power `p^L`. This fixes the valuations of all positive window terms `u−i`. Let their total demand be

`D = ∑ i ∈ range(k+1), v_p(u−i)`.

Impose `n + p^L ≡ u (mod p^(L+D+b))`. The low residue preserves every window valuation, while the next `D+b` base-p positions force carries when adding `n+n`. Mathlib's exact binomial valuation formula counts these carries and proves the required surplus.

For a prescribed progression, the proof chooses `u = r + M*(k+1)` and a sufficiently large `L`. It checks generalized Chinese remainder compatibility explicitly: `gcd(M,p^E)` divides `p^L`. This covers the important case where `p` already divides `M`. It lifts the resulting solution above both `k` and the old base, and chooses a new period divisible by the old period.

Finally, induction over `S` refines the progression once per prime. Each new period is a multiple of the previous period, so all earlier prime inequalities remain true.

## Validation

The complete source, including all local lemmas, generalized CRT proof, and finite-set induction, passed one final check:

- Lean **4.33.1**.
- Mathlib pin **0df444a360eaa60ab8c11dca51a86af692955474**.
- Exit code **0**, elapsed **7.343668 seconds**.
- **Warnings treated as errors**, one Lean thread, 7,168 MiB Lean memory limit.
- **Zero warning or error diagnostics**.
- Nine printed axiom reports, all containing only `propext`, `Classical.choice`, and `Quot.sound`.
- Peak child resident memory: **6,573,300 KiB**.
- Complete proof source: **11,346 bytes**.
- Source SHA-256: **d93d5a1cf3092359e7a55890c69778beb60cb0912dcb7d8a8f3017b0bc7db0b5**.
- Checked source SHA-256: **c862b7d23ae2fecd56f370a3d93f8291428900e512f0ebb22b9a66b396ed5452**.

`FinitePrimeProgressions.lean` is the standalone reusable source. `CompleteCheck.lean` contains that same entire source followed by the nine axiom checks. There are no assumed local helper lemmas, placeholders, native decision procedures, or new axioms.

The three source parts are also supplied, together with the exact check script, log, and machine-readable receipt. Running `run_complete_check.py` in the original workspace regenerates the combined source and harness; elsewhere, run the complete harness directly in a Lean environment with the stated Mathlib pin.

## Scope of the remaining problem

Erdős 396 asks whether every `k` admits an `n` for which the whole product `n(n−1)…(n−k)` divides `binom(2n,n)`. That requires the inequality at every prime dividing the window, including primes that depend on the constructed `n`.

Here `S` must be fixed before choosing the progression. One cannot replace it after the construction by the prime divisors of the resulting window. The theorem therefore supplies a rigorously checked finite-prime component, and does not settle the all-prime existence question.

Primary problem source: https://www.erdosproblems.com/396

Team board: https://lefttosolve.com/p/Erdos396.erdos_396

## Why this is a research bundle

The bounded target audit in `target-mapping/REPORT.md` compared nine nearby registered interfaces against seven canonical reduction files. It found no unproved registered step that this theorem closes on its own. The closest finite-prime construction, `.R2.H1`, already has an upstream proof in PR 41251; nearby open targets require all-prime control or density estimates beyond this theorem. The audit snapshot and supporting exact source records are included. This publication creates a separate research branch and does not submit an official proof PR or register an artificial reduction.
