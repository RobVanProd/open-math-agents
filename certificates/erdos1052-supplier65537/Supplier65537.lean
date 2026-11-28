import FormalConjectures.ErdosProblems.«1052»
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Canonical 65537 supplier accounting for Erdős #1052

Partial helper certificate for the a = 16 (mod 32) unitary-perfect-number branch.
The main endpoints import Erdos1052.IsUnitaryPerfect, prove the Euler product,
and retain every substantive branch hypothesis. This file does not prove the
assigned H1 bound, finiteness of unitary perfect numbers, or Erdős #1052.

Formalization and assembly: @RobVanProd with OpenAI Codex (GPT-6 Astra Pro).
Copied and adapted prior proofs are credited in the sections below and README.
Environment: Lean 4.33.1; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

/-
# Canonical unitary Euler product

The declaration bodies in this file are copied unchanged from the proved R1
reduction by @adammcarter. Only the enclosing namespace is changed. Source:
https://github.com/lefttosolve2/open-math-agents/blob/7c0b1c9626710132362a9b7afcd903cc802b2e47/reductions/Erdos1052.erdos_1052.R1.lean

This certificate imports the canonical Erdős1052 definition. It does not use
its unresolved finiteness or evenness declarations. No substitute definition
or additional Euler-product assumption appears in the final wrapper.
-/

namespace Erdos1052UnitaryProduct

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end Erdos1052UnitaryProduct

/-
# Exact valuation at the Fermat-prime seed 65537

For a congruent to 16 modulo 32, this file proves
  padicValNat 65537 (2^a + 1) = 1 + padicValNat 65537 a.

This is a direct specialization of the classical lifting-the-exponent lemma,
using Mathlib's padicValNat.pow_add_pow. The exponent is 16 times an odd
number, 2^16+1=65537, and 65537 does not divide 16.

The result is a helper for an Erdős #1052 unitary-perfect-number branch. It
does not prove finiteness of that branch or the parent conjecture.
Formalization: @RobVanProd with OpenAI Codex (GPT-6 Astra Pro).
Mathlib's multiplicity development credits Tian Chen and Mantas Bakšys.
-/

namespace Erdos1052SeedValuation

theorem prime_65537 : Nat.Prime 65537 := by norm_num

/-- LTE for the odd powers of the residue -1 modulo the seed prime. -/
theorem valuation_65536_odd_power {n : ℕ} (hn : Odd n) :
    padicValNat 65537 (65536 ^ n + 1) = 1 + padicValNat 65537 n := by
  let : Fact (Nat.Prime 65537) := ⟨prime_65537⟩
  have h := padicValNat.pow_add_pow (p := 65537) (x := 65536) (y := 1)
    (by decide : Odd 65537) (by norm_num) (by norm_num) hn
  simpa only [one_pow, show (65536 : ℕ) + 1 = 65537 by decide,
    padicValNat_self] using h

/-- The exact seed valuation, including the contribution from the exponent a. -/
theorem valuation_65537_of_mod32 {a : ℕ} (ha : a % 32 = 16) :
    padicValNat 65537 (2 ^ a + 1) = 1 + padicValNat 65537 a := by
  let : Fact (Nat.Prime 65537) := ⟨prime_65537⟩
  let n : ℕ := 2 * (a / 32) + 1
  have hn : Odd n := ⟨a / 32, rfl⟩
  have ha' : a = 16 * n := by
    have h := Nat.div_add_mod a 32
    dsimp [n]
    omega
  have hval16 : padicValNat 65537 16 = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num)
  have hval_a : padicValNat 65537 a = padicValNat 65537 n := by
    rw [ha', padicValNat.mul (by decide) hn.pos.ne', hval16, zero_add]
  have hpower : (2 : ℕ) ^ a = 65536 ^ n := by
    rw [ha', pow_mul]
    norm_num
  rw [hpower, hval_a]
  exact valuation_65536_odd_power hn

end Erdos1052SeedValuation

/-
# Exact supplier valuations from the unitary Euler product

This component takes the Euler product as an explicit input. The final package
must discharge it with the proved theorem for the canonical
`Erdos1052.IsUnitaryPerfect`, rather than retain it as an additional assumption.

The canonical product identity is proved by @adammcarter in
`OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul`, at upstream commit
7c0b1c9626710132362a9b7afcd903cc802b2e47. The valuation-conservation method is
standard; related finite demand budgets already appear in reduction R2.H2.R3.
This file does not use the unproved Higgs or monotone-closure assertions in
arXiv:2605.20475v2.
-/

namespace Erdos1052SupplierBalance

/-- An odd prime supplied by one component is a prime factor of `n`.
This standard argument follows the component lemma in the public Fermat
reduction by @Pixelstorm44. -/
theorem component_prime_divides {n p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : p ∈ n.primeFactors)
    (hprod : ∏ b ∈ n.primeFactors, (1 + b ^ n.factorization b) = 2 * n)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  have h : q ∣ 2 * n := by
    rw [← hprod]
    exact (by simpa only [Nat.add_comm] using hd : q ∣ 1 + p ^ n.factorization p).trans
      (Finset.dvd_prod_of_mem (fun b => 1 + b ^ n.factorization b) hp)
  exact (hq.dvd_mul.mp h).resolve_left fun hd2 =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)

/-- The full exponent supplied to an odd prime is its exponent in `n`. -/
theorem valuation_balance {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization q) =
      n.factorization q := by
  have hqnd : ¬ q ∣ 2 := fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have h := congrArg (fun m : ℕ => m.factorization q) hprod
  rw [Nat.factorization_prod_apply (fun p _ => by omega),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqnd, zero_add] at h
  simpa only [Nat.add_comm] using h

/-- A prime-power component cannot supply a copy of its own prime. -/
theorem self_valuation_zero {n q : ℕ} (hq : q.Prime) (hqn : q ∈ n.primeFactors) :
    (q ^ n.factorization q + 1).factorization q = 0 := by
  have he : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
    (show q ∈ n.factorization.support by simpa only [Nat.support_factorization] using hqn)
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q he)).mp hd)

/-- Supplier valuation contributed by odd components other than the target. -/
def oddSupplierValuation (n q : ℕ) : ℕ :=
  ∑ p ∈ (n.primeFactors.erase 2).erase q,
    padicValNat q (p ^ n.factorization p + 1)

/-- Exact conservation after removing the seed at `2` and the zero self-term. -/
theorem seed_and_odd_suppliers {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) (htwo : 2 ∣ n) (hqn : q ∣ n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization q =
      padicValNat q (2 ^ padicValNat 2 n + 1) + oddSupplierValuation n q := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn⟩
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩
  have hqmem' : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hqmem⟩
  have hsum := valuation_balance hn hq hq2 hprod
  have hfirst := Finset.sum_erase_add n.primeFactors
    (fun p => (p ^ n.factorization p + 1).factorization q) h2mem
  have hsecond := Finset.sum_erase_add (n.primeFactors.erase 2)
    (fun p => (p ^ n.factorization p + 1).factorization q) hqmem'
  rw [self_valuation_zero hq hqmem, add_zero] at hsecond
  rw [← hsecond, hsum] at hfirst
  simpa only [oddSupplierValuation, Nat.factorization_def _ hq,
    Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using hfirst.symm

/-- Any target lower bound beyond the seed must be paid by odd suppliers. -/
theorem supplier_deficit {n q K B : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hq2 : q ≠ 2) (htwo : 2 ∣ n) (hqn : q ∣ n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hK : K ≤ n.factorization q)
    (hB : padicValNat q (2 ^ padicValNat 2 n + 1) ≤ B) :
    K ≤ B + oddSupplierValuation n q := by
  have h := seed_and_odd_suppliers hn hq hq2 htwo hqn hprod
  omega

end Erdos1052SupplierBalance

/-
# The exponent of 65537 under genuine thick-branch restrictions

This fragment follows the checked `no_second_five` and
`component_odd_multiple` proofs by @mfmiami in PR 40260, pinned at
645ee0ea690f21ead79bd0c6ea4f5675be5e770f. The use of the 19-component to
exclude a second 5, followed by the 17 and 257 witnesses, was described for
this branch by @ayutaz in public note 207144. The component argument also
appears in the public Fermat reduction by @Pixelstorm44.

The fragment requires the preceding SeedValuation and SupplierBalance
components. The final canonical wrapper must discharge the Euler-product
input from `Erdos1052.IsUnitaryPerfect`.
-/

namespace Erdos1052SupplierBalance

theorem no_second_five_of_product {n p : ℕ} (hn : n ≠ 0)
    (hprod : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2 * n)
    (h25 : ¬ 5 ^ 2 ∣ n) (h19 : 19 ∣ n) (he19 : n.factorization 19 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hne : p ≠ 19) :
    ¬ 5 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hsub : ({19, p} : Finset ℕ) ⊆ n.primeFactors := by
    exact Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨by decide, h19, hn⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩))
  have hh := Finset.prod_dvd_prod_of_subset _ _
    (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair (Ne.symm hne), hprod, he19, pow_one] at hh
  have h25d : 25 ∣ 2 * n :=
    (mul_dvd_mul (by decide : 5 ∣ 1 + 19) (by simpa [add_comm] using hd)).trans hh
  exact h25 ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25d)

theorem component_divisor_at_odd_multiple {p q e d : ℕ}
    (hd : q ∣ p ^ d + 1) (he : e = d * (2 * (e / (2 * d)) + 1)) :
    q ∣ p ^ e + 1 := by
  have ho : Odd (2 * (e / (2 * d)) + 1) := ⟨e / (2 * d), rfl⟩
  have ht := ho.nat_add_dvd_pow_add_pow (p ^ d) 1
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hd.trans ht

/-- The witness primes 11, 5, 17, 257 force a factor 16 in the exponent. -/
theorem sixteen_dvd_exponent65537 {n : ℕ} (hn : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hq : 65537 ∣ n) (h19 : 19 ∣ n) (he19 : n.factorization 19 = 1)
    (h25 : ¬ 5 ^ 2 ∣ n) (h11 : ¬ 11 ∣ n) (h17 : ¬ 17 ∣ n)
    (h257 : ¬ 257 ∣ n) : 16 ∣ n.factorization 65537 := by
  let e := n.factorization 65537
  have hp := Erdos1052SeedValuation.prime_65537
  have hqmem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hq, hn⟩
  have hexclude {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (hqn : ¬ q ∣ n) :
      ¬ q ∣ 65537 ^ e + 1 := fun hd =>
    hqn (component_prime_divides hqp hq2 hqmem hprod hd)
  have h1 : e % 2 ≠ 1 := by
    intro hr
    exact hexclude (q := 11) (by norm_num) (by decide) h11
      (component_divisor_at_odd_multiple (d := 1) (by norm_num) (by omega))
  have h2 : e % 4 ≠ 2 := by
    intro hr
    exact no_second_five_of_product hn hprod h25 h19 he19 hp hq (by decide)
      (component_divisor_at_odd_multiple (d := 2) (by norm_num) (by omega))
  have h4 : e % 8 ≠ 4 := by
    intro hr
    exact hexclude (q := 17) (by norm_num) (by decide) h17
      (component_divisor_at_odd_multiple (d := 4) (by norm_num) (by omega))
  have h8 : e % 16 ≠ 8 := by
    intro hr
    exact hexclude (q := 257) (by norm_num) (by decide) h257
      (component_divisor_at_odd_multiple (d := 8) (by norm_num) (by omega))
  change 16 ∣ e
  omega

private theorem residue_of_sixteen_dvd {e s : ℕ} (he : 16 ∣ e) (hs : e = 1 + s) :
    s % 16 = 15 ∧ 15 ≤ s := by omega

/-- If the seed's exponent has no 65537 factor, odd suppliers carry 15 modulo 16.
The sum counts valuations, and may receive several units from one component. -/
theorem supplier_residue65537 {n : ℕ} (hn : n ≠ 0)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (ha : padicValNat 2 n % 32 = 16)
    (hq : 65537 ∣ n) (h19 : 19 ∣ n) (he19 : n.factorization 19 = 1)
    (h25 : ¬ 5 ^ 2 ∣ n) (h11 : ¬ 11 ∣ n) (h17 : ¬ 17 ∣ n)
    (h257 : ¬ 257 ∣ n) (hqa : ¬ 65537 ∣ padicValNat 2 n) :
    oddSupplierValuation n 65537 % 16 = 15 ∧ 15 ≤ oddSupplierValuation n 65537 := by
  have hapos : 16 ≤ padicValNat 2 n := by
    simpa only [ha] using Nat.mod_le (padicValNat 2 n) 32
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 16).trans hapos)
  have hbal := seed_and_odd_suppliers hn Erdos1052SeedValuation.prime_65537
    (by decide) htwo hq hprod
  have hseed : padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 := by
    rw [Erdos1052SeedValuation.valuation_65537_of_mod32 ha,
      padicValNat.eq_zero_of_not_dvd hqa, add_zero]
  have h16 := sixteen_dvd_exponent65537 hn hprod hq h19 he19 h25 h11 h17 h257
  apply residue_of_sixteen_dvd h16
  exact hbal.trans (congrArg (fun t => t + oddSupplierValuation n 65537) hseed)

end Erdos1052SupplierBalance

/-
# Counterexamples to two proposed inference steps, and a safe refinement rule

The source under review is arXiv:2605.20475v2, Proposition 1 proof and Lemma 2
proof. These theorems refute specific arithmetic inferences appearing in those
proofs. They do not refute the full propositions or the unitary-perfect-number
conjecture. The canonical n=60 context is supplied in the final wrapper.

The valid replacement below requires an odd multiplier of an existing exponent.
An arbitrary increase of that exponent does not preserve its prime factors.
-/

namespace Erdos1052SourceAudit

/-- The predecessor of an odd prime need not divide its odd power plus one. -/
theorem predecessor_divisibility_counterexample :
    Nat.Prime 5 ∧ Odd (1 : ℕ) ∧ ¬ ((5 : ℕ) - 1 ∣ 5 ^ 1 + 1) := by
  decide

/-- Raising an exponent can lower the component's 2-adic contribution. -/
theorem exponent_increase_counterexample :
    (1 : ℕ) ≤ 2 ∧ padicValNat 2 (3 ^ 1 + 1) = 2 ∧
      padicValNat 2 (3 ^ 2 + 1) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by decide, ?_, ?_⟩
  · change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  · change padicValNat 2 (2 * 5) = 1
    rw [padicValNat.mul (by decide) (by decide), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]

theorem component_two_valuation_not_monotone :
    ¬ Monotone (fun e : ℕ => padicValNat 2 (3 ^ e + 1)) := by
  intro h
  have hh := h (show (1 : ℕ) ≤ 2 by decide)
  dsimp only at hh
  have hc := exponent_increase_counterexample
  rw [hc.2.1, hc.2.2] at hh
  omega

/-- An odd multiple of an exponent preserves all factors of its old component. -/
theorem odd_exponent_refinement_divides (x e m : ℕ) (hm : Odd m) :
    x ^ e + 1 ∣ x ^ (e * m) + 1 := by
  have h := hm.nat_add_dvd_pow_add_pow (x ^ e) 1
  simpa only [one_pow, pow_mul] using h

/-- Under the safe refinement rule, every prime valuation is nondecreasing. -/
theorem odd_exponent_refinement_valuation (p x e m : ℕ) (hp : p.Prime) (hm : Odd m) :
    padicValNat p (x ^ e + 1) ≤ padicValNat p (x ^ (e * m) + 1) := by
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (by omega)).mp
  exact pow_padicValNat_dvd.trans (odd_exponent_refinement_divides x e m hm)

end Erdos1052SourceAudit

namespace Erdos1052Supplier

open Erdos1052SeedValuation Erdos1052SupplierBalance Erdos1052UnitaryProduct

/-- In the 16 modulo 32 exponent class, the seed forces 65537 into n. -/
theorem fermat16_prime_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) : 65537 ∣ n := by
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩
  have hv := valuation_65537_of_mod32 ha
  have hs : 65537 ∣ 2 ^ padicValNat 2 n + 1 :=
    dvd_of_one_le_padicValNat (by omega)
  apply component_prime_divides prime_65537 (by decide) h2mem (prod_eq_two_mul hn)
  simpa only [Nat.factorization_def _ Nat.prime_two] using hs

/-- The exact canonical supplier balance, with the Euler product proved. -/
theorem fermat16_supplier_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 32 = 16) :
    n.factorization 65537 = 1 + padicValNat 65537 (padicValNat 2 n) +
      oddSupplierValuation n 65537 := by
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h := seed_and_odd_suppliers hn.2.ne' prime_65537 (by decide)
    htwo (fermat16_prime_divides hn ha) (prod_eq_two_mul hn)
  rwa [valuation_65537_of_mod32 ha] at h

/-- The basic debt bound retains an explicit lower bound on the target exponent. -/
theorem fermat16_supplier_debt_of_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 32 = 16)
    (he : 16 ≤ n.factorization 65537) (hna : ¬ 65537 ∣ padicValNat 2 n) :
    15 ≤ oddSupplierValuation n 65537 := by
  have h := fermat16_supplier_balance hn ha
  rw [padicValNat.eq_zero_of_not_dvd hna] at h
  omega

/-- The residue records the full multiple-of-sixteen restriction. -/
theorem fermat16_supplier_residue_of_exponent {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 32 = 16)
    (he : 16 ∣ n.factorization 65537) (hna : ¬ 65537 ∣ padicValNat 2 n) :
    oddSupplierValuation n 65537 % 16 = 15 := by
  have h := fermat16_supplier_balance hn ha
  rw [padicValNat.eq_zero_of_not_dvd hna] at h
  omega

/-- The extra valuation in a cannot occur below the first compatible multiple. -/
theorem no_fermat_factor_below_cutoff {a : ℕ} (ha : a % 32 = 16)
    (hbound : a < 1048592) : ¬ 65537 ∣ a := by
  intro hd
  obtain ⟨t, ht⟩ := hd
  have htmod : t % 32 = 16 := by
    rw [ht, Nat.mul_mod] at ha
    norm_num at ha
    exact ha
  have htge : 16 ≤ t := by omega
  rw [ht] at hbound
  omega

/-- A prime below the allowed repeated-prime range occurs at most once. -/
theorem small_prime_square_excluded {n p : ℕ} {S : Finset ℕ}
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsmall : p < 128) : ¬ p ^ 2 ∣ n := by
  intro hsq
  have hm := hmin p ((hS p).mpr ⟨hp, hp2, hsq⟩)
  omega

theorem nineteen_factorization_one {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h19 : 19 ∣ n) : n.factorization 19 = 1 := by
  have hp : Nat.Prime 19 := by norm_num
  have hlo := hp.factorization_pos_of_dvd hn h19
  have hsq := small_prime_square_excluded hS hmin hp (by decide) (by decide)
  have hhi : ¬ 2 ≤ n.factorization 19 := fun h =>
    hsq ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- A canonical consequence of the actual thick-branch restrictions.
The factor 16 in the 65537 exponent and the Euler product are both proved. -/
theorem fermat16_supplier_debt_of_restrictions {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (ha : padicValNat 2 n % 32 = 16) (h19 : 19 ∣ n)
    (h11 : ¬ 11 ∣ n) (h17 : ¬ 17 ∣ n) (h257 : ¬ 257 ∣ n)
    (hna : ¬ 65537 ∣ padicValNat 2 n) :
    oddSupplierValuation n 65537 % 16 = 15 ∧ 15 ≤ oddSupplierValuation n 65537 := by
  have h25 := small_prime_square_excluded hS hmin (show Nat.Prime 5 by norm_num)
    (by decide) (by decide)
  have he19 := nineteen_factorization_one hn.2.ne' hS hmin h19
  exact supplier_residue65537 hn.2.ne' (prod_eq_two_mul hn) ha
    (fermat16_prime_divides hn ha) h19 he19 h25 h11 h17 h257 hna

/-- Below the first compatible 65537 multiple, no extra exclusion on a is needed. -/
theorem fermat16_supplier_debt_below_cutoff {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (ha : padicValNat 2 n % 32 = 16) (h19 : 19 ∣ n)
    (h11 : ¬ 11 ∣ n) (h17 : ¬ 17 ∣ n) (h257 : ¬ 257 ∣ n)
    (hbound : padicValNat 2 n < 1048592) :
    oddSupplierValuation n 65537 % 16 = 15 ∧ 15 ≤ oddSupplierValuation n 65537 := by
  exact fermat16_supplier_debt_of_restrictions hn hS hmin ha h19 h11 h17 h257
    (no_fermat_factor_below_cutoff ha hbound)

/-- The stated small-prime list in the assigned branch supplies the exclusions. -/
theorem fermat16_supplier_debt_of_branch {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (ha : padicValNat 2 n % 32 = 16) (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨
        q = 223 ∨ q = 991 ∨ q = 1783)
    (hna : ¬ 65537 ∣ padicValNat 2 n) :
    oddSupplierValuation n 65537 % 16 = 15 ∧ 15 ≤ oddSupplierValuation n 65537 := by
  have h11 : ¬ 11 ∣ n := by
    intro hd
    have h := hsmall 11 (by norm_num) hd (by decide)
    omega
  have h17 : ¬ 17 ∣ n := by
    intro hd
    have h := hsmall 17 (by norm_num) hd (by decide)
    omega
  have h257 : ¬ 257 ∣ n := by
    intro hd
    have h := hsmall 257 (by norm_num) hd (by decide)
    omega
  exact fermat16_supplier_debt_of_restrictions hn hS hmin ha h19 h11 h17 h257 hna

/-- This counterexample to a paper's intermediate inference occurs in a genuine UPN. -/
theorem predecessor_failure_in_unitary_perfect :
    Erdos1052.IsUnitaryPerfect 60 ∧ (60 : ℕ).factorization 5 = 1 ∧
      ¬ ((5 : ℕ) - 1 ∣ 5 ^ (60 : ℕ).factorization 5 + 1) := by
  have hp : Nat.Prime 5 := by norm_num
  have hlo := hp.factorization_pos_of_dvd (by decide : (60 : ℕ) ≠ 0)
    (by decide : 5 ∣ 60)
  have hhi : ¬ 2 ≤ (60 : ℕ).factorization 5 := fun h =>
    (by decide : ¬ (5 : ℕ) ^ 2 ∣ 60)
      ((hp.pow_dvd_iff_le_factorization (by decide)).mpr h)
  have he : (60 : ℕ).factorization 5 = 1 := by omega
  refine ⟨Erdos1052.isUnitaryPerfect_60, he, ?_⟩
  rw [he]
  norm_num

end Erdos1052Supplier

-- Transitive axiom audit for every theorem in this certificate.
#print axioms Erdos1052UnitaryProduct.mem_udiv
#print axioms Erdos1052UnitaryProduct.self_mem_udiv
#print axioms Erdos1052UnitaryProduct.proper_eq_erase
#print axioms Erdos1052UnitaryProduct.sum_udiv_eq_sum_proper_add
#print axioms Erdos1052UnitaryProduct.sum_udiv_of_isUnitaryPerfect
#print axioms Erdos1052UnitaryProduct.factorization_of_mem_udiv
#print axioms Erdos1052UnitaryProduct.ppart_ne_zero
#print axioms Erdos1052UnitaryProduct.factorization_ppart
#print axioms Erdos1052UnitaryProduct.primeFactors_ppart
#print axioms Erdos1052UnitaryProduct.ppart_mem_udiv
#print axioms Erdos1052UnitaryProduct.eq_ppart_of_mem_udiv
#print axioms Erdos1052UnitaryProduct.sum_udiv_eq_prod
#print axioms Erdos1052UnitaryProduct.prod_eq_two_mul
#print axioms Erdos1052SeedValuation.prime_65537
#print axioms Erdos1052SeedValuation.valuation_65536_odd_power
#print axioms Erdos1052SeedValuation.valuation_65537_of_mod32
#print axioms Erdos1052SupplierBalance.component_prime_divides
#print axioms Erdos1052SupplierBalance.valuation_balance
#print axioms Erdos1052SupplierBalance.self_valuation_zero
#print axioms Erdos1052SupplierBalance.seed_and_odd_suppliers
#print axioms Erdos1052SupplierBalance.supplier_deficit
#print axioms Erdos1052SupplierBalance.no_second_five_of_product
#print axioms Erdos1052SupplierBalance.component_divisor_at_odd_multiple
#print axioms Erdos1052SupplierBalance.sixteen_dvd_exponent65537
#print axioms Erdos1052SupplierBalance.supplier_residue65537
#print axioms Erdos1052SourceAudit.predecessor_divisibility_counterexample
#print axioms Erdos1052SourceAudit.exponent_increase_counterexample
#print axioms Erdos1052SourceAudit.component_two_valuation_not_monotone
#print axioms Erdos1052SourceAudit.odd_exponent_refinement_divides
#print axioms Erdos1052SourceAudit.odd_exponent_refinement_valuation
#print axioms Erdos1052Supplier.fermat16_prime_divides
#print axioms Erdos1052Supplier.fermat16_supplier_balance
#print axioms Erdos1052Supplier.fermat16_supplier_debt_of_exponent
#print axioms Erdos1052Supplier.fermat16_supplier_residue_of_exponent
#print axioms Erdos1052Supplier.no_fermat_factor_below_cutoff
#print axioms Erdos1052Supplier.small_prime_square_excluded
#print axioms Erdos1052Supplier.nineteen_factorization_one
#print axioms Erdos1052Supplier.fermat16_supplier_debt_of_restrictions
#print axioms Erdos1052Supplier.fermat16_supplier_debt_below_cutoff
#print axioms Erdos1052Supplier.fermat16_supplier_debt_of_branch
#print axioms Erdos1052Supplier.predecessor_failure_in_unitary_perfect
