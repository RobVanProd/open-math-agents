# Positive finite-prime subprogressions for Erdős 396

This is a complete ordinary proof of the finite-prime progression theorem, following LeviathOfNoesia's construction in root desk note **#256582**. The entire Lean proof, including the single-prime carry lemmas, generalized CRT assembly, and finite-set induction, passed Lean 4.33.1 on 29 November 2026 in 7.343668 seconds, with warnings treated as errors, no diagnostics, and nine reports listing only the three standard axioms. See `FinitePrimeProgressions.lean`, `CompleteCheck.lean`, and `complete-verification.json` for the exact source and check record.

Write

\[
B(n)=\binom{2n}{n},\qquad W_k(n)=n(n-1)\cdots(n-k).
\]

All valuations are at a prime `p`. Every use of `W_k(n)` below has `n>k`, so none of its factors is zero.

## Final statement

Given natural numbers `k,r,M,b` with `M>0`, and a finite set `S` consisting of primes, there exist natural numbers `A,d` such that

\[
A>k,\quad d>0,\quad M\mid d,\quad A\equiv r\pmod M,
\]

and, simultaneously for every integer `t≥0` and every `p∈S`,

\[
v_p(W_k(A+dt))+b\le v_p(B(A+dt)).
\]

Thus a whole subprogression of any prescribed progression pays the window demand, with a fixed surplus, at every chosen prime. The finite set is essential: this gives no control over untested primes and does not solve the all-prime Erdős conjecture.

Checked Lean interface:

```lean
theorem finite_prime_progression
    (k r M b : ℕ) (S : Finset ℕ)
    (hM : 0 < M) (hS : ∀ p ∈ S, p.Prime) :
    ∃ A d : ℕ, k < A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
      ∀ t : ℕ, ∀ p ∈ S,
        ((A + d*t).descFactorial (k+1)).factorization p + b ≤
          (A + d*t).centralBinom.factorization p
```

The complete checked theorem is `Erdos396FinitePrime.finite_prime_progression` in `FinitePrimeProgressions.lean`.

## 1. Fixing the low residue fixes the window demand

Let `p` be prime. Suppose `k<u<p^L`, and put

\[
D=\sum_{i=0}^{k}v_p(u-i).
\]

If `n>k` and `n≡u (mod p^L)`, then

\[
v_p(n-i)=v_p(u-i)\qquad(0\le i\le k).
\]

Indeed, `0<u-i<p^L`, so `v=v_p(u-i)<L`. Congruence modulo `p^L` preserves both divisibility by `p^v` and nondivisibility by `p^(v+1)`. Applying this to the two positive integers `n-i` and `u-i` proves the equality. Summing gives `v_p(W_k(n))=D`.

This does not require `p>k`, `p∤M`, or oddness of `p`.

## 2. Appending a block forces a prescribed number of carries

Fix any natural `H`, and assume

\[
n+p^L\equiv u\pmod {p^{L+H}},\qquad 0\le u<p^L.
\]

For each `j` with `L<j≤L+H`, reduce that congruence modulo `p^j` and let `z=n mod p^j`. Then

\[
z+p^L\equiv u\pmod {p^j}.
\]

Since `z+p^L>u`, two congruent numbers separated in this order differ by at least one modulus:

\[
u+p^j\le z+p^L.
\]

Also `p^j≥2p^L`, because `p≥2` and `j≥L+1`. Consequently `p^j≤2z`. This is exactly the carry condition at position `j` in the addition `n+n` in base `p`.

Kummer's formula therefore supplies at least `H` factors of `p` in `B(n)`. It includes `p=2` without a separate argument. For `H=0`, the conclusion is the empty lower bound and remains valid.

The checked Lean source uses `Nat.factorization_choose'` and counts the explicit interval `Icc (L+1) (L+H)`, whose cardinality is `H`. Taking the formula's cutoff larger than both `log_p(2n)` and `L+H` avoids an additional logarithmic-bound lemma.

## 3. The exact local surplus lemma

In the first section's setting choose `H=D+b`. Suppose

\[
n+p^L\equiv u\pmod {p^{L+D+b}},\qquad n>k.
\]

Reduction modulo `p^L` gives `n≡u (mod p^L)`, so the window demand is exactly `D`. Section 2 gives at least `D+b` carries, hence

\[
v_p(W_k(n))+b\le v_p(B(n)).
\]

The source uses this exact interface, with factorization rather than an informal valuation abbreviation:

```lean
theorem local_descFactorial_surplus
    {p n k u L b : ℕ} (hp : p.Prime) (hkn : k < n)
    (hku : k < u) (hu : u < p ^ L)
    (hblock : Nat.ModEq
      (p ^ (L + ((∑ i ∈ Finset.range (k + 1), (u - i).factorization p) + b)))
      (n + p ^ L) u) :
    (n.descFactorial (k + 1)).factorization p + b ≤
      n.centralBinom.factorization p
```

The row-product bridge uses `Nat.descFactorial_eq_prod_range` and `Nat.factorization_prod_apply`. All row factors are positive because `n>k`.

## 4. Fitting the local block inside an arbitrary progression

Now fix `M>0` and a prescribed residue `r`. Choose

\[
u=r+M(k+1)>k.
\]

Choose `L` large enough that both `M<p^L` and `u<p^L`. For example, `L=M+u+1` works, using `L<p^L` for `p≥2`. Set

\[
D=\sum_{i=0}^{k}v_p(u-i),\quad H=D+b,\quad E=L+H,
\quad R=u+p^E-p^L.
\]

These are natural integers and `u≤R<p^E`, since `p^E≥p^L>u`. The desired block is precisely `n≡R (mod p^E)`.

We must check compatibility with `n≡r (mod M)`. Let `g=gcd(M,p^E)`. Since `g` divides a power of the prime `p`, write `g=p^t`. Furthermore

\[
g\le M<p^L,
\]

so `t<L`, and hence `g∣p^L`. Also `g∣M` and `g∣p^E`. Since `u≡r (mod M)`, this proves

\[
R=u+p^E-p^L\equiv r\pmod g.
\]

The generalized Chinese remainder theorem gives a natural number `c` satisfying both congruences. A convenient period is `d=M*p^E`; no least-period claim is needed. Every number `c+d*s` satisfies both congruences.

Choose a base above both `k` and the old base `r`, for instance

\[
A=c+d(k+r+1).
\]

Then `A>max(k,r)`, and every `A+d*t` satisfies the local surplus lemma. This establishes the single-prime refinement with the extra condition `r<A`, useful for the finite-set induction.

Useful existing Lean tools are `Nat.chineseRemainder'` for compatible possibly noncoprime moduli, `Nat.dvd_prime_pow` for writing `g` as a power of `p`, and `Nat.modEq_iff_exists_eq_add` for the later subprogression embedding.

## 5. Induction over the finite set of primes

For `S=∅`, take `A=r+M(k+1)` and `d=M`.

Suppose a progression `A+d*t` already works for a finite set `S`. Apply the single-prime refinement to modulus `d`, prescribed base `A`, and a new prime `p`. It yields `A'>max(k,A)`, a positive `d'` divisible by `d`, and `A'≡A (mod d)`, with the new prime's surplus bound on every `A'+d'*t`.

Every such new term is at least `A` and is congruent to `A` modulo `d`. Therefore it equals `A+d*s` for some natural `s`, so it retains every old prime's bound. Divisibility of periods and congruence to the original residue are transitive. This proves the final theorem for `S∪{p}`.

The construction accommodates any fixed finite window and any fixed surplus. It does not claim an effective small witness: its purpose is to show that finitely many local requirements never obstruct the prescribed progression.

## What is new work here, and what is reused

Credit the ordinary construction to **LeviathOfNoesia, note #256582**. The current work turns its positive direction into precise reusable Lean interfaces. The original note's negative direction is already formalized elsewhere and is excluded from this task. Existing exact quotient identities and aligned `n+1` carry lemmas are useful background but are not being resubmitted as new results.
