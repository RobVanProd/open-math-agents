import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-!
Complete structural toolkit for the exponent-eleven finite prime forest.
All companion proof bodies are included below; local case development may
import this compiled module, while the official submission will inline it.
-/

/- Source component: DivisibilityFacts.lean -/

/-
Divisibility facts for the finite prime forest in the exponent-eleven branch.
Only the displayed divisibility is assumed; no equality balance is used.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace E11Forest

open Finset

/-- A finite product of distinct primes has exponent one exactly on its support. -/
theorem prime_product_factorization (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) (q : ℕ) :
    (∏ p ∈ R, p).factorization q = if q ∈ R then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hR p hp).ne_zero)]
  calc
    (∑ p ∈ R, p.factorization q) = ∑ p ∈ R, if p = q then 1 else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [(hR p hp).factorization]
      simp only [Finsupp.single_apply]
    _ = _ := by simp

/-- The right-hand side exposes the separate two-, three-, and support budgets. -/
theorem residual_factorization (R : Finset ℕ) (b q : ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    (2 ^ b * 2187 * (∏ p ∈ R, p)).factorization q =
      (if q = 2 then b else 0) + (if q = 3 then 7 else 0) +
        (if q ∈ R then 1 else 0) := by
  classical
  have hprod : (∏ p ∈ R, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hR p hp).ne_zero)
  rw [Nat.factorization_mul (by positivity) hprod,
    Nat.factorization_mul (by positivity) (by decide : (2187 : ℕ) ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, prime_product_factorization R hR q,
    show (2187 : ℕ) = 3 ^ 7 by decide,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp only [Finsupp.single_apply, eq_comm]

/-- Divisibility bounds the sum of all supplier valuations at each prime. -/
theorem divisor_valuation_budget (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p)) (q : ℕ) :
    (∑ p ∈ R, (p + 1).factorization q) ≤
      (if q = 2 then b else 0) + (if q = 3 then 7 else 0) +
        (if q ∈ R then 1 else 0) := by
  have hplus : ∀ p ∈ R, p + 1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have hleft : (∏ p ∈ R, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr hplus
  have hprod : (∏ p ∈ R, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hR p hp).ne_zero)
  have hright : 2 ^ b * 2187 * (∏ p ∈ R, p) ≠ 0 := by positivity
  have hv := (Nat.factorization_le_iff_dvd hleft hright).mpr hdiv q
  rw [Nat.factorization_prod_apply hplus,
    residual_factorization R b q hR] at hv
  exact hv

/-- Away from two and three, the entire supplier family has budget at most one. -/
theorem outside_prime_budget (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q : ℕ} (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    (∑ p ∈ R, (p + 1).factorization q) ≤ if q ∈ R then 1 else 0 := by
  simpa only [if_neg hq2, if_neg hq3, zero_add] using
    divisor_valuation_budget R b hR hdiv q

/-- Every supplier prime other than two and three lies in the prime support. -/
theorem supplier_closed (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {p q : ℕ} (hp : p ∈ R) (hq : q.Prime)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqp : q ∣ p + 1) : q ∈ R := by
  have hpositive : 0 < (p + 1).factorization q :=
    hq.factorization_pos_of_dvd (by omega) hqp
  have hsingle : (p + 1).factorization q ≤ ∑ r ∈ R, (r + 1).factorization q :=
    single_le_sum (f := fun r => (r + 1).factorization q)
      (fun _ _ => Nat.zero_le _) hp
  have htotal := outside_prime_budget R b hR hdiv hq2 hq3
  by_contra hnot
  simp only [if_neg hnot] at htotal
  omega

/-- There is at most one supplier for any prime already in the support. -/
theorem suppliers_card_le_one (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q : ℕ} (hq : q ∈ R) : (R.filter (fun p => q ∣ p + 1)).card ≤ 1 := by
  have htotal : (∑ p ∈ R, (p + 1).factorization q) ≤ 1 := by
    simpa only [if_pos hq] using
      outside_prime_budget R b (fun p hp => (hR p hp).1) hdiv
        (hR q hq).2.1 (hR q hq).2.2
  have hcount : (R.filter (fun p => q ∣ p + 1)).card ≤
      ∑ p ∈ R, (p + 1).factorization q := by
    rw [card_filter]
    apply sum_le_sum
    intro p _
    by_cases hd : q ∣ p + 1
    · simp only [if_pos hd]
      exact Nat.succ_le_of_lt ((hR q hq).1.factorization_pos_of_dvd (by omega) hd)
    · simp [hd]
  exact hcount.trans htotal

/-- Two suppliers for a prime in the support must be the same vertex. -/
theorem supplier_unique (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q p r : ℕ} (hq : q ∈ R) (hp : p ∈ R) (hr : r ∈ R)
    (hqp : q ∣ p + 1) (hqr : q ∣ r + 1) : p = r := by
  exact (card_le_one.mp (suppliers_card_le_one R b hR hdiv hq)) p
    (mem_filter.mpr ⟨hp, hqp⟩) r (mem_filter.mpr ⟨hr, hqr⟩)

/-- No supplier can use a prime from the support with multiplicity two. -/
theorem supplier_squarefree (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q p : ℕ} (hq : q ∈ R) (hp : p ∈ R) : ¬q ^ 2 ∣ p + 1 := by
  have htotal : (∑ r ∈ R, (r + 1).factorization q) ≤ 1 := by
    simpa only [if_pos hq] using
      outside_prime_budget R b (fun r hr => (hR r hr).1) hdiv
        (hR q hq).2.1 (hR q hq).2.2
  have hsingle : (p + 1).factorization q ≤ ∑ r ∈ R, (r + 1).factorization q :=
    single_le_sum (f := fun r => (r + 1).factorization q)
      (fun _ _ => Nat.zero_le _) hp
  intro hpow
  have htwo : 2 ≤ (p + 1).factorization q :=
    ((hR q hq).1.pow_dvd_iff_le_factorization (by omega)).mp hpow
  omega

/-- The total number of factors of three available to the entire forest is seven. -/
theorem three_budget (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p)) :
    (∑ p ∈ R, (p + 1).factorization 3) ≤ 7 := by
  have hnot : 3 ∉ R := fun h => (hR 3 h).2.2 rfl
  simpa [hnot] using divisor_valuation_budget R b (fun p hp => (hR p hp).1) hdiv 3

end E11Forest

/- Source component: PathBound.lean -/

/-
Generic rational weighted path bound for the exponent-eleven finite forest.

The complete erasing-minimum proof below is adapted from
Proof40320H1.path_bound_w3, credited to @DPS0340 in the provided upstream proof.
Only the weight has been parameterized; no sibling proof or open target is imported.
-/

namespace E11Forest

open scoped BigOperators

/-- The abundance factor discounted by its three-adic successor valuation. -/
def weighted_factor (rho : ℚ) (p : ℕ) : ℚ :=
  (1 + 1 / (p : ℚ)) * rho ^ ((p + 1).factorization 3)

theorem weighted_factor_pos {rho : ℚ} (hrho : 0 < rho) (p : ℕ) :
    0 < weighted_factor rho p := by
  unfold weighted_factor
  have hbase : (0 : ℚ) < 1 + 1 / (p : ℚ) := by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  exact mul_pos hbase (pow_pos hrho _)

private theorem weighted_path_bound_aux (w : ℕ → ℚ) (hw : ∀ p, 0 < w p)
    (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hw _) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h; have := hlt p hpP (hpq ▸ hqP); omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left; exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right; exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := fun h =>
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, w p
        = w q * ∏ p ∈ P.erase q, w p := (Finset.mul_prod_erase P w hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' (hw _).le
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

/-- Compress a strictly descending collection of disjoint paths into its roots.
The root factors need only dominate the positive vertex weights and satisfy
the one-edge transfer inequality. -/
theorem weighted_path_bound (w : ℕ → ℚ) (hw : ∀ p, 0 < w p)
    (g : ℕ → ℕ) (β : ℕ → ℚ) (P : Finset ℕ)
    (hlt : ∀ p ∈ P, g p ∈ P → g p < p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p')
    (hβ : ∀ p ∈ P, w p ≤ β p)
    (hstep : ∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) :
    (∏ p ∈ P, w p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
  weighted_path_bound_aux w hw g β P.card P rfl hlt hinj hβ hstep

/-- Multiplying the local discounts adds their natural exponents. -/
theorem weighted_product_eq (rho : ℚ) (P : Finset ℕ) :
    (∏ p ∈ P, weighted_factor rho p) =
      (∏ p ∈ P, (1 + 1 / (p : ℚ))) *
        rho ^ (∑ p ∈ P, (p + 1).factorization 3) := by
  unfold weighted_factor
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- A valuation budget B costs at most the common discount rho^B. -/
theorem abundance_mul_pow_le_weighted_product {rho : ℚ} {P : Finset ℕ} {B : ℕ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hB : ∑ p ∈ P, (p + 1).factorization 3 ≤ B) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) * rho ^ B ≤
      ∏ p ∈ P, weighted_factor rho p := by
  rw [weighted_product_eq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hrho.le hrho1 hB)
    (Finset.prod_nonneg fun p _ => by positivity)

/-- Weighted path compression with any valuation budget, in particular B=7. -/
theorem abundance_mul_pow_le_roots {rho : ℚ} {P : Finset ℕ} {B : ℕ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hB : ∑ p ∈ P, (p + 1).factorization 3 ≤ B)
    (g : ℕ → ℕ) (β : ℕ → ℚ)
    (hlt : ∀ p ∈ P, g p ∈ P → g p < p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p')
    (hβ : ∀ p ∈ P, weighted_factor rho p ≤ β p)
    (hstep : ∀ p ∈ P, g p ∈ P →
      weighted_factor rho (g p) * β p ≤ β (g p)) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) * rho ^ B ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  exact (abundance_mul_pow_le_weighted_product hrho hrho1 hB).trans
    (weighted_path_bound (weighted_factor rho) (weighted_factor_pos hrho)
      g β P hlt hinj hβ hstep)

/-- Equivalent quotient form of the root-product bound. -/
theorem abundance_le_root_product_div_pow {rho : ℚ} {P : Finset ℕ} {B : ℕ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hB : ∑ p ∈ P, (p + 1).factorization 3 ≤ B)
    (g : ℕ → ℕ) (β : ℕ → ℚ)
    (hlt : ∀ p ∈ P, g p ∈ P → g p < p)
    (hinj : ∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p')
    (hβ : ∀ p ∈ P, weighted_factor rho p ≤ β p)
    (hstep : ∀ p ∈ P, g p ∈ P →
      weighted_factor rho (g p) * β p ≤ β (g p)) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) ≤
      (∏ q ∈ P.filter (fun q => g q ∉ P), β q) / rho ^ B := by
  exact (le_div_iff₀ (pow_pos hrho B)).mpr
    (abundance_mul_pow_le_roots hrho hrho1 hB g β hlt hinj hβ hstep)

/-- The rational abundance is the successor product divided by the prime product. -/
theorem abundance_eq_product_ratio {P : Finset ℕ} (hpos : ∀ p ∈ P, 0 < p) :
    (∏ p ∈ P, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
  field_simp

/-- Transfer a natural product comparison to a lower bound on rational abundance.
For the registered finite-forest target, take a=1601 and b=1000. -/
theorem nat_ratio_le_abundance {P : Finset ℕ} {a b : ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hb : 0 < b)
    (hbound : a * (∏ p ∈ P, p) ≤ b * (∏ p ∈ P, (p + 1))) :
    (a : ℚ) / b ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hprod : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : (a : ℚ) * (∏ p ∈ P, (p : ℚ)) ≤
      (b : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) := by
    have hcast0 : ((a * (∏ p ∈ P, p) : ℕ) : ℚ) ≤
        ((b * (∏ p ∈ P, (p + 1)) : ℕ) : ℚ) := by
      exact_mod_cast hbound
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hcast0
  rw [abundance_eq_product_ratio hpos, div_le_div_iff₀ hbq hprod]
  simpa only [mul_comm] using hcast

end E11Forest



/- Source component: Predecessor.lean -/

/-
Prime predecessor selection for a divisibility-form forest.
The construction and growth argument are adapted from the public Graham-path
lemmas in OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1. All proof bodies are included.
-/

namespace E11Forest

open Finset

theorem successor_growth {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_predecessor (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_three_factorization {m : ℕ} (hm : 0 < m)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ m → c = 3) :
    ∃ a b : ℕ, m = 2 ^ a * 3 ^ b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨k, rfl⟩ := hpm
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hm
      have hklt : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      obtain ⟨a, b, hk⟩ := ih k hklt hk0
        (fun c hc hc2 hck => h c hc hc2 (dvd_mul_of_dvd_right hck p))
      by_cases hp2 : p = 2
      · exact ⟨a + 1, b, by rw [hp2, hk]; ring⟩
      · have hp3 : p = 3 := h p hp hp2 (dvd_mul_right p k)
        exact ⟨a, b + 1, by rw [hp3, hk]; ring⟩

end E11Forest

/- Source component: DefaultPotential.lean -/

/-
Parameterized default potentials for the exponent-eleven divisibility forest.

The default potential, its domination estimate, and its transfer estimate are
adapted from DPS0340's public Proof40320H1.beta0 construction. The discount is
now an arbitrary rational in (0,1]. Every comparison proof is included here;
the full weighted_factor and successor_growth bodies are supplied by the
companion source parts in the complete Mathlib-only verification harness.
-/

namespace E11Forest

/-- The default bound at a prime, with a sharper residue-two branch. -/
def default_potential (rho : ℚ) (p : ℕ) : ℚ :=
  (if p % 3 = 2 then (2 * (p : ℚ) + 2) / (2 * (p : ℚ) - 1)
   else ((p : ℚ) + 1) / ((p : ℚ) - 1)) *
    rho ^ ((p + 1).factorization 3)

theorem potential_one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have h1 : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
    field_simp
  rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem potential_B_anti {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem potential_B_step {c p : ℕ} (hc : 2 ≤ c) (hge : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hge' : 2 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hge
  have h1 : (1 : ℚ) + 1 / (c : ℚ) = ((c : ℚ) + 1) / (c : ℚ) := by
    field_simp
  rw [h1, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  have hprod : (0 : ℚ) ≤ ((c : ℚ) + 1) * ((p : ℚ) + 1 - 2 * (c : ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem weight_le_default {rho : ℚ} (hrho : 0 < rho) {p : ℕ} (hp : 2 ≤ p) :
    weighted_factor rho p ≤ default_potential rho p := by
  unfold weighted_factor default_potential
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho.le _)
  split_ifs
  · have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have h1 : (1 : ℚ) + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
      field_simp
    rw [h1, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact potential_one_add_le_B hp

theorem default_le_B {rho : ℚ} (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    {p : ℕ} (hp : 2 ≤ p) :
    default_potential rho p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  unfold default_potential
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : rho ^ ((p + 1).factorization 3) ≤ 1 := pow_le_one₀ hrho.le hrho1
  have hBnn : (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hbase :
      (if p % 3 = 2 then (2 * (p : ℚ) + 2) / (2 * (p : ℚ) - 1)
       else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
        ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    split_ifs
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · exact le_rfl
  calc _ ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) *
        rho ^ ((p + 1).factorization 3) :=
      mul_le_mul_of_nonneg_right hbase (pow_nonneg hrho.le _)
    _ ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) * 1 :=
      mul_le_mul_of_nonneg_left hpow hBnn
    _ = _ := mul_one _

theorem potential_successor_growth_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c % 3 = 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hcp : c ∣ p + 1) : 4 * c ≤ p + 1 := by
  have h2c : 2 * c ∣ p + 1 := by
    have hodd : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd
      hodd hcp
  obtain ⟨k, hk⟩ := h2c
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk1 : k ≠ 1 := by
    rintro rfl
    have hc5 : 5 ≤ c := by have := hc.two_le; omega
    have h3 : 3 ∣ p := by omega
    have hp3 : p = 3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    omega
  have hk2 : 2 ≤ k := by omega
  nlinarith

theorem default_step {rho : ℚ} (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcp : c ∣ p + 1) :
    weighted_factor rho c * default_potential rho p ≤ default_potential rho c := by
  have hbp := default_le_B hrho hrho1 hp.two_le
  have hw0 : (0 : ℚ) ≤ weighted_factor rho c := (weighted_factor_pos hrho c).le
  calc weighted_factor rho c * default_potential rho p
      ≤ weighted_factor rho c * (((p : ℚ) + 1) / ((p : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hbp hw0
    _ = ((1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1))) *
          rho ^ ((c + 1).factorization 3) := by unfold weighted_factor; ring
    _ ≤ default_potential rho c := by
        unfold default_potential
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho.le _)
        split_ifs with hmod
        · have h4c := potential_successor_growth_mod_three hc hc2 hmod hp hp2 hcp
          have hge : 4 * c - 1 ≤ p := by omega
          have hc2' : 2 ≤ c := hc.two_le
          have h4c2 : 2 ≤ 4 * c - 1 := by omega
          have hanti := potential_B_anti h4c2 hge
          have h1c : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hanti h1c
          have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc2'
          have hcast : ((4 * c - 1 : ℕ) : ℚ) = 4 * (c : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ 4 * c)]
            push_cast
            ring
          rw [hcast] at hmul
          have hid : (1 + 1 / (c : ℚ)) *
              ((4 * (c : ℚ) - 1 + 1) / (4 * (c : ℚ) - 1 - 1)) =
              (2 * (c : ℚ) + 2) / (2 * (c : ℚ) - 1) := by
            have h1 : (4 * (c : ℚ) - 1 - 1) =
                2 * (2 * (c : ℚ) - 1) := by ring
            have h2 : (4 * (c : ℚ) - 1 + 1) = 4 * (c : ℚ) := by ring
            rw [h1, h2]
            have hc0 : (c : ℚ) ≠ 0 := by linarith
            have hd0 : 2 * (c : ℚ) - 1 ≠ 0 := by linarith
            field_simp
            ring
          linarith
        · exact potential_B_step hc.two_le (successor_growth hc hc2 hp hp2 hcp)

/-- A positive three-valuation and a scalar cutoff make every tail root harmless. -/
theorem default_le_one_of_lower_bound {rho : ℚ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) {L q : ℕ}
    (hL : 2 ≤ L) (hLq : L ≤ q) (hv : 1 ≤ (q + 1).factorization 3)
    (hthreshold : (2 * (L : ℚ) + 2) * rho ≤ 2 * (L : ℚ) - 1) :
    default_potential rho q ≤ 1 := by
  have h3 : 3 ∣ q + 1 := Nat.dvd_of_factorization_pos (by omega)
  have hmod : q % 3 = 2 := by omega
  have hL' : (2 : ℚ) ≤ L := by exact_mod_cast hL
  have hLq' : (L : ℚ) ≤ q := by exact_mod_cast hLq
  have hpow : rho ^ ((q + 1).factorization 3) ≤ rho := by
    simpa using pow_le_pow_of_le_one hrho.le hrho1 hv
  have htail : (2 * (q : ℚ) + 2) * rho ≤ 2 * (q : ℚ) - 1 := by
    have hprod : (0 : ℚ) ≤ ((q : ℚ) - L) * (1 - rho) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold default_potential
  rw [if_pos hmod]
  calc (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) *
        rho ^ ((q + 1).factorization 3)
      ≤ (2 * (q : ℚ) + 2) / (2 * (q : ℚ) - 1) * rho :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (by linarith) (by linarith))
    _ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      simpa using htail

end E11Forest

/- Source component: BudgetCore.lean -/

/-
Budget and exclusion helpers for the finite exponent-eleven certificate.
This component uses the complete DivisibilityFacts source in the assembled
Mathlib-only proof; its check harness includes that source verbatim.
-/

namespace E11Forest

open Finset

/-- A mandatory core leaves at most the unspent portion of a finite sum. -/
theorem outside_core_sum_budget {R core : Finset ℕ} {f : ℕ → ℕ}
    {spent tokens : ℕ} (hcore : core ⊆ R)
    (hbudget : (∑ p ∈ R, f p) ≤ spent + tokens)
    (hspent : spent ≤ ∑ p ∈ core, f p) :
    (∑ p ∈ R \ core, f p) ≤ tokens := by
  have hsplit : (∑ p ∈ R \ core, f p) + (∑ p ∈ core, f p) =
      ∑ p ∈ R, f p := sum_sdiff hcore
  omega

/-- Every term outside a mandatory core is bounded by the remaining budget. -/
theorem outside_core_sum_bound {R core : Finset ℕ} {f : ℕ → ℕ}
    {spent tokens : ℕ} (hcore : core ⊆ R)
    (hbudget : (∑ p ∈ R, f p) ≤ spent + tokens)
    (hspent : spent ≤ ∑ p ∈ core, f p)
    {p : ℕ} (hp : p ∈ R) (hpnot : p ∉ core) : f p ≤ tokens := by
  have hsingle : f p ≤ ∑ q ∈ R \ core, f q :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hp, hpnot⟩)
  exact hsingle.trans (outside_core_sum_budget hcore hbudget hspent)

/-- A prime power dividing the core successor product consumes that many
valuation units, leaving only `tokens` outside the core. -/
theorem outside_core_valuation_budget {R core : Finset ℕ}
    {q spent tokens : ℕ} (hcore : core ⊆ R) (hq : q.Prime)
    (hbudget : (∑ p ∈ R, (p + 1).factorization q) ≤ spent + tokens)
    (hspent : q ^ spent ∣ ∏ p ∈ core, (p + 1)) :
    (∑ p ∈ R \ core, (p + 1).factorization q) ≤ tokens := by
  have hprod : (∏ p ∈ core, (p + 1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hcoreval : spent ≤ ∑ p ∈ core, (p + 1).factorization q := by
    have hv := (hq.pow_dvd_iff_le_factorization hprod).mp hspent
    rwa [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at hv
  exact outside_core_sum_budget hcore hbudget hcoreval

/-- Each outside successor has valuation at most the remaining core budget. -/
theorem outside_core_valuation_bound {R core : Finset ℕ}
    {q spent tokens : ℕ} (hcore : core ⊆ R) (hq : q.Prime)
    (hbudget : (∑ p ∈ R, (p + 1).factorization q) ≤ spent + tokens)
    (hspent : q ^ spent ∣ ∏ p ∈ core, (p + 1))
    {p : ℕ} (hp : p ∈ R) (hpnot : p ∉ core) :
    (p + 1).factorization q ≤ tokens := by
  have hsingle : (p + 1).factorization q ≤
      ∑ r ∈ R \ core, (r + 1).factorization q :=
    single_le_sum (f := fun r => (r + 1).factorization q)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hp, hpnot⟩)
  exact hsingle.trans (outside_core_valuation_budget hcore hq hbudget hspent)

/-- Certificate exclusion: an outside vertex cannot exceed the unspent
three-adic budget, whose total is seven in the registered residual problem. -/
theorem outside_core_three_pow_not_dvd (R core : Finset ℕ) (b spent tokens : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hcore : core ⊆ R) (hspent : 3 ^ spent ∣ ∏ q ∈ core, (q + 1))
    (htokens : spent + tokens = 7)
    {p : ℕ} (hp : p ∈ R) (hpnot : p ∉ core) :
    ¬3 ^ (tokens + 1) ∣ p + 1 := by
  have hbudget : (∑ q ∈ R, (q + 1).factorization 3) ≤ spent + tokens := by
    rw [htokens]
    exact three_budget R b hR hdiv
  have hv := outside_core_valuation_bound hcore Nat.prime_three hbudget hspent hp hpnot
  intro hpow
  have hlarge : tokens + 1 ≤ (p + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization
    (Nat.succ_ne_zero p)).mp hpow
  omega

/-- Certificate exclusion from a prime known to be absent from the support. -/
theorem absent_prime_not_supplier (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hqnot : q ∉ R) (hp : p ∈ R) : ¬q ∣ p + 1 := by
  intro hd
  exact hqnot (supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hq hq2 hq3 hd)

/-- Certificate exclusion from a prime whose unique supplier is already fixed. -/
theorem owned_prime_not_supplier (R : Finset ℕ) (b : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    {q owner p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (howner : owner ∈ R) (howned : q ∣ owner + 1)
    (hp : p ∈ R) (hne : p ≠ owner) : ¬q ∣ p + 1 := by
  have hqR := supplier_closed R b (fun r hr => (hR r hr).1) hdiv
    howner hq hq2 hq3 howned
  intro hd
  exact hne (supplier_unique R b hR hdiv hqR hp howner hd howned)

end E11Forest

/- Source component: EdgeCertificate.lean -/

/-
Finite certificates for successor exclusions in a prime divisibility forest.
The multiplier enumeration generalizes DPS0340's public `child_case_wit`.
All eight exclusion rules are proved from explicit structural hypotheses;
the external numerical search is not trusted by any theorem here.
-/

namespace E11Forest

/-- The facts used by a finite case certificate. -/
structure CaseContext (R : Finset ℕ) (forbid core noSupplier : List ℕ)
    (tokens : ℕ) : Prop where
  primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2
  absent : ∀ p ∈ R, p ∉ forbid
  closed : ∀ p ∈ R, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → q ∈ R
  noSquare : ∀ p ∈ R, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → ¬q ^ 2 ∣ p + 1
  noUsed : ∀ p ∈ R, ∀ s ∈ core, ∀ q : ℕ,
    q.Prime → q ≠ 2 → q ≠ 3 → q ∣ s + 1 → p ≠ s → ¬q ∣ p + 1
  noHighThree : ∀ p ∈ R, p ∉ core → ¬3 ^ (tokens + 1) ∣ p + 1
  noSupplied : ∀ p ∈ R, ∀ q ∈ noSupplier, ¬q ∣ p + 1

/-- `(tag,q,s)` identifies an allowed successor or a checked reason to exclude it.
Tags: 0 live; 1 composite; 2 absent; 3 absent divisor; 4 smaller predecessor;
5 repeated prime; 6 already used prime; 7 three-adic budget; 8 forbidden supplier. -/
def vertexWitnessValid (c p : ℕ) (allowed forbid core noSupplier : List ℕ)
    (tokens : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  if w.1 = 0 then decide (p ∈ allowed)
  else if w.1 = 1 then decide (1 < w.2.1 ∧ w.2.1 < p ∧ p % w.2.1 = 0)
  else if w.1 = 2 then decide (p ∈ forbid)
  else if w.1 = 3 then decide (w.2.1 ∈ forbid ∧ w.2.1.Prime ∧
    w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧ (p + 1) % w.2.1 = 0)
  else if w.1 = 4 then decide (w.2.1.Prime ∧ w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧
    w.2.1 < c ∧ (p + 1) % w.2.1 = 0)
  else if w.1 = 5 then decide (w.2.1.Prime ∧ w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧
    (p + 1) % (w.2.1 ^ 2) = 0)
  else if w.1 = 6 then decide (w.2.2 ∈ core ∧ w.2.1.Prime ∧
    w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧ (w.2.2 + 1) % w.2.1 = 0 ∧
    p ≠ w.2.2 ∧ (p + 1) % w.2.1 = 0)
  else if w.1 = 7 then decide (p ∉ core ∧ (p + 1) % (3 ^ (tokens + 1)) = 0)
  else if w.1 = 8 then decide (w.2.1 ∈ noSupplier ∧ (p + 1) % w.2.1 = 0)
  else false

theorem vertex_witness_sound {R : Finset ℕ} {forbid core noSupplier : List ℕ}
    {tokens c p : ℕ} {allowed : List ℕ} {w : ℕ × ℕ × ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) (hp : p ∈ R)
    (hleast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q)
    (hv : vertexWitnessValid c p allowed forbid core noSupplier tokens w = true) :
    p ∈ allowed := by
  unfold vertexWitnessValid at hv
  split_ifs at hv with h0 h1 h2 h3 h4 h5 h6 h7 h8
  · exact of_decide_eq_true hv
  · have hd := of_decide_eq_true hv
    have hdiv : w.2.1 ∣ p := Nat.dvd_of_mod_eq_zero hd.2.2
    rcases (ctx.primes p hp).1.eq_one_or_self_of_dvd w.2.1 hdiv with he | he <;> omega
  · exact False.elim (ctx.absent p hp (of_decide_eq_true hv))
  · have hd := of_decide_eq_true hv
    have hqR := ctx.closed p hp w.2.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2)
    exact False.elim (ctx.absent w.2.1 hqR hd.1)
  · have hd := of_decide_eq_true hv
    have hle := hleast w.2.1 hd.1 hd.2.1 hd.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2)
    omega
  · have hd := of_decide_eq_true hv
    exact False.elim (ctx.noSquare p hp w.2.1 hd.1 hd.2.1 hd.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2))
  · have hd := of_decide_eq_true hv
    exact False.elim (ctx.noUsed p hp w.2.2 hd.1 w.2.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2.1) hd.2.2.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2.2.2))
  · have hd := of_decide_eq_true hv
    exact False.elim (ctx.noHighThree p hp hd.1 (Nat.dvd_of_mod_eq_zero hd.2))
  · have hd := of_decide_eq_true hv
    exact False.elim (ctx.noSupplied p hp w.2.1 hd.1 (Nat.dvd_of_mod_eq_zero hd.2))

/-- A vertex exclusion certificate has no live outcome and no minimum constraint. -/
theorem absent_of_vertex_witness {R : Finset ℕ} {forbid core noSupplier : List ℕ}
    {tokens p : ℕ} {w : ℕ × ℕ × ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens)
    (hv : vertexWitnessValid 0 p [] forbid core noSupplier tokens w = true) : p ∉ R := by
  intro hp
  have hm := vertex_witness_sound ctx hp (fun _ _ _ _ _ => Nat.zero_le _) hv
  exact List.not_mem_nil hm

def allEdgeWitnesses (c : ℕ) (allowed forbid core noSupplier : List ℕ)
    (tokens : ℕ) (wits : List (ℕ × ℕ × ℕ)) : Bool :=
  (List.range wits.length).all (fun i =>
    vertexWitnessValid c (2 * (i + 1) * c - 1) allowed forbid core noSupplier tokens
      (wits.getD i (0, 0, 0)))

/-- The finite table covers every small multiplier; all larger values enter the
analytic tail. Its entries are checked by ordinary kernel reduction. -/
theorem child_cases_of_witnesses {R : Finset ℕ} {forbid core noSupplier : List ℕ}
    {tokens c p : ℕ} {allowed : List ℕ} {wits : List (ℕ × ℕ × ℕ)}
    (ctx : CaseContext R forbid core noSupplier tokens)
    (hdec : allEdgeWitnesses c allowed forbid core noSupplier tokens wits = true)
    (hp : p ∈ R) (hcp : c ∣ p + 1) (hc : c.Prime) (hc2 : c ≠ 2)
    (hleast : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) :
    p ∈ allowed ∨ 2 * (wits.length + 1) * c - 1 ≤ p := by
  have h2c : 2 * c ∣ p + 1 := by
    have hodd : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp ((ctx.primes p hp).1.odd_of_ne_two (ctx.primes p hp).2)
      omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd
      hodd hcp
  obtain ⟨k, hk⟩ := h2c
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk
    · omega
  by_cases hkm : k - 1 < wits.length
  · left
    have hpeq : p = 2 * ((k - 1) + 1) * c - 1 := by
      have : 2 * ((k - 1) + 1) * c = 2 * c * k := by
        rw [Nat.sub_add_cancel hk1]
        ring
      omega
    have hv := (List.all_eq_true.mp hdec) (k - 1) (List.mem_range.mpr hkm)
    rw [← hpeq] at hv
    exact vertex_witness_sound ctx hp hleast hv
  · right
    have hkle : wits.length + 1 ≤ k := by omega
    have : 2 * (wits.length + 1) * c ≤ 2 * c * k := by nlinarith
    omega

end E11Forest

/- Source component: ContextBuild.lean -/

/-
Build certificate contexts directly from the registered divisibility hypothesis,
then extend their known absences with a sequentially checked finite dependency
list. All underlying structural proof bodies are included in the complete
Mathlib-only verification harness.
-/

namespace E11Forest

open scoped BigOperators

/-- The finite certificate rules follow from divisibility and a mandatory core. -/
theorem case_context_of_divisibility (R : Finset ℕ) (b : ℕ)
    (forbid core noSupplier : List ℕ) (spent tokens : ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hforbid : ∀ p ∈ forbid, p ∉ R)
    (hcore : core.toFinset ⊆ R)
    (hspent : 3 ^ spent ∣ ∏ q ∈ core.toFinset, (q + 1))
    (htokens : spent + tokens = 7)
    (hnoSupplier : ∀ p ∈ R, ∀ q ∈ noSupplier, ¬q ∣ p + 1) :
    CaseContext R forbid core noSupplier tokens := by
  refine ⟨fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩,
    fun p hp hpf => hforbid p hpf hp, ?_, ?_, ?_, ?_, hnoSupplier⟩
  · intro p hp q hq hq2 hq3 hd
    exact supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hq hq2 hq3 hd
  · intro p hp q hq hq2 hq3 hpow
    have hqd : q ∣ p + 1 := dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hpow
    have hqR := supplier_closed R b (fun r hr => (hR r hr).1) hdiv
      hp hq hq2 hq3 hqd
    exact supplier_squarefree R b hR hdiv hqR hp hpow
  · intro p hp s hs q hq hq2 hq3 hqs hne
    have hsR : s ∈ R := hcore (by simpa using hs)
    exact owned_prime_not_supplier R b hR hdiv hq hq2 hq3 hsR hqs hp hne
  · intro p hp hpnot
    exact outside_core_three_pow_not_dvd R core.toFinset b spent tokens
      hR hdiv hcore hspent htokens hp (by simpa using hpnot)

/-- A proved absence can be added to the list without changing any other rule. -/
theorem context_extend_absent {R : Finset ℕ} {forbid core noSupplier : List ℕ}
    {tokens p : ℕ} (ctx : CaseContext R forbid core noSupplier tokens) (hp : p ∉ R) :
    CaseContext R (p :: forbid) core noSupplier tokens := by
  refine ⟨ctx.primes, ?_, ctx.closed, ctx.noSquare, ctx.noUsed, ctx.noHighThree,
    ctx.noSupplied⟩
  intro q hq hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · subst q
    exact hp hq
  · exact ctx.absent q hq hmem

/-- Check absence witnesses in dependency order, adding each successful vertex
to the forbidden list before checking the next witness. -/
def absenceDAGValid (forbid core noSupplier : List ℕ) (tokens : ℕ) :
    List (ℕ × (ℕ × ℕ × ℕ)) → Bool
  | [] => true
  | (p, w) :: rest =>
      vertexWitnessValid 0 p [] forbid core noSupplier tokens w &&
        absenceDAGValid (p :: forbid) core noSupplier tokens rest

/-- The accumulated forbidden list after processing a list of absences. -/
def absenceDAGForbid (forbid : List ℕ) : List (ℕ × (ℕ × ℕ × ℕ)) → List ℕ
  | [] => forbid
  | (p, _) :: rest => absenceDAGForbid (p :: forbid) rest

/-- Every successfully checked dependency list yields a valid extended context. -/
theorem absence_dag_sound {R : Finset ℕ} {forbid core noSupplier : List ℕ}
    {tokens : ℕ} {dag : List (ℕ × (ℕ × ℕ × ℕ))}
    (ctx : CaseContext R forbid core noSupplier tokens)
    (hv : absenceDAGValid forbid core noSupplier tokens dag = true) :
    CaseContext R (absenceDAGForbid forbid dag) core noSupplier tokens := by
  induction dag generalizing forbid with
  | nil =>
      exact ctx
  | cons entry rest ih =>
      obtain ⟨p, w⟩ := entry
      simp only [absenceDAGValid, Bool.and_eq_true] at hv
      exact ih (context_extend_absent ctx (absent_of_vertex_witness ctx hv.1)) hv.2

end E11Forest

/- Source component: PotentialCertificate.lean -/

namespace E11Forest

/-- A small multiplication-and-remainder certificate determines a three-adic
valuation without trusting evaluation of `Nat.factorization`. -/
theorem v3_eq_of_mul {p u e : ℕ} (he : p + 1 = u * 3 ^ e) (hu : ¬3 ∣ u) :
    (p + 1).factorization 3 = e := by
  have hu0 : u ≠ 0 := by
    intro hzero
    exact hu (hzero ▸ dvd_zero 3)
  rw [he, Nat.factorization_mul hu0 (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu, Nat.prime_three.factorization_pow]
  simp

/-- A verified rational tail inequality handles every unlisted large successor. -/
theorem potential_step_from_cut {rho : ℚ} {beta : ℕ → ℚ} {c p cut : ℕ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hp : 2 ≤ p) (hcut : 2 ≤ cut)
    (hle : cut ≤ p) (hbeta : beta p ≤ default_potential rho p)
    (hnumeric : weighted_factor rho c * (((cut : ℚ) + 1) / ((cut : ℚ) - 1)) ≤ beta c) :
    weighted_factor rho c * beta p ≤ beta c := by
  have hup := hbeta.trans ((default_le_B hrho hrho1 hp).trans (potential_B_anti hcut hle))
  exact (mul_le_mul_of_nonneg_left hup (weighted_factor_pos hrho c).le).trans hnumeric

/-- A vertex without an override inherits the universal transfer estimate. -/
theorem potential_step_default {rho : ℚ} {beta : ℕ → ℚ} {c p : ℕ}
    (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hcp : c ∣ p + 1) (hbeta : beta p ≤ default_potential rho p)
    (hdefault : beta c = default_potential rho c) :
    weighted_factor rho c * beta p ≤ beta c := by
  rw [hdefault]
  exact (mul_le_mul_of_nonneg_left hbeta (weighted_factor_pos hrho c).le).trans
    (default_step hrho hrho1 hc hc2 hp hp2 hcp)

/-- Powers of two and three certify that a mandatory vertex is a root. -/
theorem smooth_of_two_three {p a b : ℕ} (he : p + 1 = 2 ^ a * 3 ^ b) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 3 := by
  intro q hq hq2 hd
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h2 | h3
  · have hqeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    exact False.elim (hq2 hqeq)
  · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)

end E11Forest

/- Source component: ForestUpper.lean -/

namespace E11Forest

open Finset

/-- A divisibility forest is bounded by any valid weighted path potential.
The hypotheses here are the structural consequences of successor-product
divisibility; no unitary-perfect equality or binary exponent estimate is used. -/
theorem forest_upper_of_facts {B : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ R, c ∣ p + 1 → c ∈ R)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ R, ∀ q ∈ R, c ∣ p + 1 → c ∣ q + 1 → p = q)
    (hbudget : ∑ p ∈ R, (p + 1).factorization 3 ≤ B)
    (rho : ℚ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (beta : ℕ → ℚ)
    (hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p)
    (hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c) :
    ∃ L : Finset ℕ, L ⊆ R ∧
      (∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) ∧
      (∀ p ∈ R, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) → p ∈ L) ∧
      (∏ p ∈ R, (1 + 1 / (p : ℚ))) * rho ^ B ≤ ∏ p ∈ L, beta p := by
  classical
  obtain ⟨g, hg⟩ := exists_predecessor ({3} : Finset ℕ)
  have hg1 (p : ℕ) (_hp : p ∈ R) (h : g p ∈ R) : g p ≠ 1 := by
    intro he
    have hprime := (hR (g p) h).1
    exact Nat.not_prime_one (he ▸ hprime)
  have hgR (p : ℕ) (hp : p ∈ R) (h : g p ≠ 1) : g p ∈ R := by
    have hc := (hg p).2.2.1 h
    exact hclosed (g p) hc.1 hc.2.1 (by simpa using hc.2.2) p hp (hg p).1
  have hpath := weighted_path_bound (weighted_factor rho) (weighted_factor_pos hrho) g beta R
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have hge := successor_growth hc.1 hc.2.1 (hR p hp).1 (hR p hp).2.1 (hg p).1
      have hc2 := hc.1.two_le
      omega)
    (fun p hp q hq h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact hunique (g p) hc.1 hc.2.1 (by simpa using hc.2.2)
        p hp q hq (hg p).1 (he ▸ (hg q).1))
    hmajor
    (fun p hp h => hstep p hp (g p) h (hg p).1
      (fun q hq hq2 hq3 hd => (hg p).2.2.2 q hq hq2 (by simpa using hq3) hd))
  refine ⟨R.filter (fun p => g p ∉ R), filter_subset _ _, ?_, ?_, ?_⟩
  · intro p hp c hc hc2 hd
    obtain ⟨hpR, hgnot⟩ := mem_filter.mp hp
    have he : g p = 1 := by
      by_contra h
      exact hgnot (hgR p hpR h)
    exact mem_singleton.mp ((hg p).2.1 he c hc hc2 hd)
  · intro p hp hroot
    apply mem_filter.mpr ⟨hp, ?_⟩
    intro hgp
    have hc := (hg p).2.2.1 (hg1 p hp hgp)
    have he := hroot (g p) hc.1 hc.2.1 (hg p).1
    exact hc.2.2 (by simp [he])
  · exact (abundance_mul_pow_le_weighted_product hrho hrho1 hbudget).trans hpath

/-- The weighted forest bound from the exact registered successor-product
divisibility. This specializes only the verified three-adic budget to seven. -/
theorem forest_upper_of_divisibility {b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (rho : ℚ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (beta : ℕ → ℚ)
    (hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p)
    (hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c) :
    ∃ L : Finset ℕ, L ⊆ R ∧
      (∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) ∧
      (∀ p ∈ R, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) → p ∈ L) ∧
      (∏ p ∈ R, (1 + 1 / (p : ℚ))) * rho ^ 7 ≤ ∏ p ∈ L, beta p := by
  apply forest_upper_of_facts hR
    (fun c hc hc2 hc3 p hp hd =>
      supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hc hc2 hc3 hd)
    (fun c hc hc2 hc3 p hp q hq hd he =>
      supplier_unique R b hR hdiv
        (supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hc hc2 hc3 hd)
        hp hq hd he)
    (three_budget R b hR hdiv) rho hrho hrho1 beta hmajor hstep

/-- A proposed root certificate contradicts the target's abundance threshold. -/
theorem contradiction_of_root_cap {b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hlower : 1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)))
    (rho : ℚ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (beta : ℕ → ℚ)
    (hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p)
    (hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c)
    (hcap : ∀ L : Finset ℕ, L ⊆ R →
      (∀ p ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →
      (∏ p ∈ L, beta p) < (1601 / 1000 : ℚ) * rho ^ 7) : False := by
  obtain ⟨L, hLR, hleaf, _hcomplete, hupper⟩ :=
    forest_upper_of_divisibility hR hdiv rho hrho hrho1 beta hmajor hstep
  have hlowerq : (1601 / 1000 : ℚ) ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)) :=
    nat_ratio_le_abundance (fun p hp => (hR p hp).1.pos) (by decide) hlower
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hlowerq
    (pow_nonneg hrho.le 7)).trans hupper)) (hcap L hLR hleaf)

end E11Forest

/- Source component: RootProduct.lean -/

/-
Parameterized root-product estimates for the exponent-eleven forest.

The finite-product deletion argument is copied in full from
Proof40320H1.prod_le_prod_filter_pos, credited to @DPS0340. The Mersenne
split follows the canonical ancestor's mersenne_bound, credited to
@adammcarter, with 8191 retained explicitly and a tail beginning at 131071.
Only the canonical ancestor is imported; no sibling proof is used.
-/

namespace E11Forest

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Delete factors at most one and enlarge a product using factors at least one. -/
theorem prod_le_prod_filter_pos {S F : Finset ℕ} {f : ℕ → ℚ}
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hle1 : ∀ x ∈ S, x ∉ F → f x ≤ 1)
    (hF1 : ∀ x ∈ F, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ F, f x := by
  have h1 : ∏ x ∈ S, f x = (∏ x ∈ S ∩ F, f x) * (∏ x ∈ S \ F, f x) := by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have h2 : ∏ x ∈ S \ F, f x ≤ 1 :=
    Finset.prod_le_one (fun x hx => hf0 x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hle1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  have h3 : ∏ x ∈ S ∩ F, f x ≤ ∏ x ∈ F, f x := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : S ∩ F ⊆ F)]
    have hnn : 0 ≤ ∏ x ∈ S ∩ F, f x :=
      Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
    have hge1 : 1 ≤ ∏ x ∈ F \ (S ∩ F), f x :=
      Finset.one_le_prod fun x hx => hF1 x (Finset.mem_sdiff.mp hx).1
    nlinarith
  have hnn : 0 ≤ ∏ x ∈ S ∩ F, f x :=
    Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
  rw [h1]
  calc (∏ x ∈ S ∩ F, f x) * (∏ x ∈ S \ F, f x)
      ≤ (∏ x ∈ S ∩ F, f x) * 1 := mul_le_mul_of_nonneg_left h2 hnn
    _ = ∏ x ∈ S ∩ F, f x := mul_one _
    _ ≤ ∏ x ∈ F, f x := h3

/-- Preserve mandatory factors, which may be below one, while bounding the rest
by optional exceptions. Removing `G` from `F` avoids counting a factor twice. -/
theorem prod_le_mandatory_mul_optional {S G F : Finset ℕ} {f : ℕ → ℚ}
    (hG : G ⊆ S) (hf0 : ∀ x ∈ S, 0 ≤ f x)
    (hle1 : ∀ x ∈ S, x ∉ G → x ∉ F → f x ≤ 1)
    (hF1 : ∀ x ∈ F \ G, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ (∏ x ∈ G, f x) * (∏ x ∈ F \ G, f x) := by
  have hrest : ∏ x ∈ S \ G, f x ≤ ∏ x ∈ F \ G, f x := by
    apply prod_le_prod_filter_pos
    · intro x hx
      exact hf0 x (Finset.mem_sdiff.mp hx).1
    · intro x hx hnot
      obtain ⟨hxS, hxG⟩ := Finset.mem_sdiff.mp hx
      exact hle1 x hxS hxG (fun hxF => hnot (Finset.mem_sdiff.mpr ⟨hxF, hxG⟩))
    · exact hF1
  have hG0 : 0 ≤ ∏ x ∈ G, f x :=
    Finset.prod_nonneg fun x hx => hf0 x (hG hx)
  calc ∏ x ∈ S, f x = (∏ x ∈ S \ G, f x) * (∏ x ∈ G, f x) :=
      (Finset.prod_sdiff hG).symm
    _ ≤ (∏ x ∈ F \ G, f x) * (∏ x ∈ G, f x) :=
      mul_le_mul_of_nonneg_right hrest hG0
    _ = (∏ x ∈ G, f x) * (∏ x ∈ F \ G, f x) := mul_comm _ _

/-- The only Mersenne primes below 131071 are 3, 7, 31, 127, and 8191. -/
theorem mersenne_small_seventeen {q k : ℕ} (hq : q.Prime)
    (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

/-- Bound Mersenne roots with 3 and 7 excluded, keeping 8191 explicit.
The remaining tail is at most 32768/32767. -/
theorem mersenne_product_bound (β : ℕ → ℚ) (L : Finset ℕ)
    (hLp : ∀ q ∈ L, q.Prime)
    (hL3 : ∀ q ∈ L, q ≠ 3) (hL7 : ∀ q ∈ L, q ≠ 7)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h31 : 1 ≤ β 31) (h127 : 1 ≤ β 127) (h8191 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ β 31 * β 127 * β 8191 * (32768 / 32767) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 131071), β q ≤
      β 31 * β 127 * β 8191 := by
    have hsub : L.filter (fun q => q < 131071) ⊆ ({31, 127, 8191} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      rcases mersenne_small_seventeen (hLp q hqL) hk hlt with h | h | h | h | h
      · exact (hL3 q hqL h).elim
      · exact (hL7 q hqL h).elim
      · simp [h]
      · simp [h]
      · simp [h]
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le) (fun q hq _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact h31
        · exact h127
        · exact h8191)
    have heq : ∏ q ∈ ({31, 127, 8191} : Finset ℕ), β q =
        β 31 * β 127 * β 8191 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [heq] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤ 32768 / 32767 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 131071), q ∈ L ∧ 131071 ≤ q := by
      intro q hq
      obtain ⟨hqL, hqge⟩ := Finset.mem_filter.mp hq
      exact ⟨hqL, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · have h31' : (0 : ℚ) ≤ β 31 := le_trans (by norm_num) h31
    have h127' : (0 : ℚ) ≤ β 127 := le_trans (by norm_num) h127
    have h8191' : (0 : ℚ) ≤ β 8191 := le_trans (by norm_num) h8191
    positivity

/-- Combine mandatory three-roots, optional three-root exceptions, and the
Mersenne tail. No choice of the weight parameter or finite exception table is
built into this statement. -/
theorem root_product_bound (β : ℕ → ℚ) (L G F3 : Finset ℕ)
    (hLp : ∀ q ∈ L, q.Prime)
    (hL3 : ∀ q ∈ L, q ≠ 3) (hL7 : ∀ q ∈ L, q ≠ 7)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hG : G ⊆ L.filter (fun q => 3 ∣ q + 1))
    (hle1 : ∀ q ∈ L, 3 ∣ q + 1 → q ∉ G → q ∉ F3 → β q ≤ 1)
    (hF1 : ∀ q ∈ F3 \ G, 1 ≤ β q)
    (h31 : 1 ≤ β 31) (h127 : 1 ≤ β 127) (h8191 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤
      (∏ q ∈ G, β q) * (∏ q ∈ F3 \ G, β q) *
        β 31 * β 127 * β 8191 * (32768 / 32767) := by
  classical
  let L3 := L.filter (fun q => 3 ∣ q + 1)
  let LM := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hsplit : ∏ q ∈ L, β q = (∏ q ∈ L3, β q) * (∏ q ∈ LM, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β).symm
  have hthree : ∏ q ∈ L3, β q ≤ (∏ q ∈ G, β q) * (∏ q ∈ F3 \ G, β q) := by
    apply prod_le_mandatory_mul_optional hG
    · intro q hq
      exact (hLβ q (Finset.mem_filter.mp hq).1).1.le
    · intro q hq hqG hqF
      obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
      exact hle1 q hqL hq3 hqG hqF
    · exact hF1
  have hMmers : ∀ q ∈ LM, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    exact hq3 ((hLleaf q hqL c hc hc2 hcd) ▸ hcd)
  have hM : ∏ q ∈ LM, β q ≤ β 31 * β 127 * β 8191 * (32768 / 32767) :=
    mersenne_product_bound β LM
      (fun q hq => hLp q (Finset.mem_filter.mp hq).1)
      (fun q hq => hL3 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hL7 q (Finset.mem_filter.mp hq).1)
      hMmers (fun q hq => hLβ q (Finset.mem_filter.mp hq).1) h31 h127 h8191
  have hM0 : (0 : ℚ) ≤ ∏ q ∈ LM, β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  have hG0 : (0 : ℚ) ≤ ∏ q ∈ G, β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (hG hq)).1).1.le
  have hF0 : (0 : ℚ) ≤ ∏ q ∈ F3 \ G, β q :=
    Finset.prod_nonneg fun q hq => le_trans (by norm_num) (hF1 q hq)
  calc ∏ q ∈ L, β q = (∏ q ∈ L3, β q) * (∏ q ∈ LM, β q) := hsplit
    _ ≤ ((∏ q ∈ G, β q) * (∏ q ∈ F3 \ G, β q)) *
        (β 31 * β 127 * β 8191 * (32768 / 32767)) :=
      mul_le_mul hthree hM hM0 (mul_nonneg hG0 hF0)
    _ = _ := by ring

/-- Specialization when no below-one mandatory factors are retained. -/
theorem root_product_bound_no_mandatory (β : ℕ → ℚ) (L F3 : Finset ℕ)
    (hLp : ∀ q ∈ L, q.Prime)
    (hL3 : ∀ q ∈ L, q ≠ 3) (hL7 : ∀ q ∈ L, q ≠ 7)
    (hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hle1 : ∀ q ∈ L, 3 ∣ q + 1 → q ∉ F3 → β q ≤ 1)
    (hF1 : ∀ q ∈ F3, 1 ≤ β q)
    (h31 : 1 ≤ β 31) (h127 : 1 ≤ β 127) (h8191 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤
      (∏ q ∈ F3, β q) * β 31 * β 127 * β 8191 * (32768 / 32767) := by
  simpa using root_product_bound β L ∅ F3 hLp hL3 hL7 hLleaf hLβ
    (Finset.empty_subset _) (fun q hq hq3 _ hqF => hle1 q hq hq3 hqF)
    (by simpa using hF1) h31 h127 h8191

end E11Forest

/- Source component: ThreeRoots.lean -/

/-
Three-smooth successor roots for two rational discount parameters.

The finite classification and the 124/125 case adapt DPS0340's public
Proof40320H1.three_leaf_beta0_le_one. The classification is extended to 299
for the 199/200 case. The finite arithmetic table is proved by kernel-checked
decide; no probabilistic primality test or external enumeration is trusted.
-/

namespace E11Forest

/-- Every small odd prime with a three-smooth successor is in this finite list. -/
theorem three_root_small_classification {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (h3 : 3 ∣ q + 1)
    (honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hlt : q < 299) :
    q ∈ ({5, 11, 17, 23, 47, 53, 71, 107, 191} : Finset ℕ) := by
  obtain ⟨a, b, hab⟩ := two_three_factorization (by omega : 0 < q + 1) honly3
  have ha1 : 1 ≤ a := by
    have h2d : 2 ∣ q + 1 := by
      have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero, one_mul] at hab
    rw [hab] at h2d
    exact (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2d)
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, pow_zero, mul_one] at hab
    rw [hab] at h3
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  have ha7 : a < 7 := by
    by_contra h
    have hge : 7 ≤ a := by omega
    have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hge
    have h2 : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb1
    have hprod := Nat.mul_le_mul h1 h2
    norm_num at hprod
    omega
  have hb5 : b < 5 := by
    by_contra h
    have hge : 5 ≤ b := by omega
    have h1 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hge
    have h2 : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
    have hprod := Nat.mul_le_mul h2 h1
    norm_num at hprod
    omega
  have hcheck : ∀ a ∈ Finset.range 7, ∀ b ∈ Finset.range 5,
      1 ≤ a → 1 ≤ b → 2 ^ a * 3 ^ b < 300 →
      2 ^ a * 3 ^ b - 1 ∈ ({5, 11, 17, 23, 47, 53, 71, 107, 191} : Finset ℕ) ∨
      ∃ d ∈ ([5, 7, 11] : List ℕ),
        d < 2 ^ a * 3 ^ b - 1 ∧ (2 ^ a * 3 ^ b - 1) % d = 0 := by
    decide
  have hqeq : q = 2 ^ a * 3 ^ b - 1 := by omega
  rcases hcheck a (Finset.mem_range.mpr ha7) b (Finset.mem_range.mpr hb5)
      ha1 hb1 (by omega) with hm | ⟨d, hdmem, hdlt, hdmod⟩
  · rwa [← hqeq] at hm
  · exfalso
    rw [← hqeq] at hdlt hdmod
    have hd1 : 1 < d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl <;> norm_num
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod)
      with h1 | h2 <;> omega

theorem three_valuation_108 : (107 + 1).factorization 3 = 3 := by
  have h108 : 107 + 1 = 2 ^ 2 * 3 ^ 3 := by norm_num
  rw [h108, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  simp

theorem three_root_default_124_le_one {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq17 : q ≠ 17) (h3 : 3 ∣ q + 1)
    (honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hnot : q ∉ ({5, 11, 23, 47, 53, 71} : Finset ℕ)) :
    default_potential (124 / 125 : ℚ) q ≤ 1 := by
  have hv1 : 1 ≤ (q + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3)
  by_cases htail : 187 ≤ q
  · exact default_le_one_of_lower_bound (by norm_num) (by norm_num)
      (L := 187) (by norm_num) htail hv1 (by norm_num)
  · have hm := three_root_small_classification hq hq2 h3 honly3 (by omega)
    have h107 : q = 107 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnot
      omega
    subst q
    unfold default_potential
    rw [three_valuation_108]
    norm_num

theorem three_root_default_199_le_one {q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hq17 : q ≠ 17) (h3 : 3 ∣ q + 1)
    (honly3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3)
    (hnot : q ∉ ({5, 11, 23, 47, 53, 71, 191} : Finset ℕ)) :
    default_potential (199 / 200 : ℚ) q ≤ 1 := by
  have hv1 : 1 ≤ (q + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3)
  by_cases htail : 299 ≤ q
  · exact default_le_one_of_lower_bound (by norm_num) (by norm_num)
      (L := 299) (by norm_num) htail hv1 (by norm_num)
  · have hm := three_root_small_classification hq hq2 h3 honly3 (by omega)
    have h107 : q = 107 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnot
      omega
    subst q
    unfold default_potential
    rw [three_valuation_108]
    norm_num

end E11Forest

/- Source component: CertificateFinish.lean -/

/-
Final assembly for finite exponent-eleven certificates.

The complete source parts for divisibility, predecessors, weighted paths,
default potentials, forest compression, and root products are included in
the verification harness. Only the canonical ancestor is imported.
-/

namespace E11Forest

open Finset

/-- Forest completeness places every mandatory three-smooth successor in the
three-root part of the root set. -/
theorem mandatory_three_roots_subset {R L G : Finset ℕ}
    (hcomplete : ∀ p ∈ R,
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) → p ∈ L)
    (hGR : G ⊆ R) (hG3 : ∀ p ∈ G, 3 ∣ p + 1)
    (hGleaf : ∀ p ∈ G, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) :
    G ⊆ L.filter (fun p => 3 ∣ p + 1) := by
  intro p hp
  exact mem_filter.mpr ⟨hcomplete p (hGR hp) (hGleaf p hp), hG3 p hp⟩

/-- Reduce a root bound to finite exception checks and the default bound away
from those exceptions. Forbidden roots never need a numerical check. Optional
exceptions whose actual potential is at most one may be omitted from `F3`. -/
theorem three_root_le_one_of_finite_exceptions
    {rho : ℚ} {beta : ℕ → ℚ} {R G F3 E forbidden : Finset ℕ}
    (hupper : ∀ p ∈ R, beta p ≤ default_potential rho p)
    (hforbidden : Disjoint R forbidden)
    (hfinite : ∀ p ∈ E, p ∉ G → p ∉ F3 → p ∉ forbidden → beta p ≤ 1)
    (hdefault : ∀ p ∈ R, 3 ∣ p + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →
      p ∉ E → default_potential rho p ≤ 1)
    {p : ℕ} (hp : p ∈ R) (hp3 : 3 ∣ p + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hpG : p ∉ G) (hpF : p ∉ F3) : beta p ≤ 1 := by
  by_cases hpE : p ∈ E
  · exact hfinite p hpE hpG hpF (fun hpX => disjoint_left.mp hforbidden hp hpX)
  · exact (hupper p hp).trans (hdefault p hp hp3 hleaf hpE)

/-- A complete finite root certificate contradicts the registered abundance
threshold. Mandatory roots may have potential below one. -/
theorem certificate_contradiction {b : ℕ} {R : Finset ℕ}
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h7 : 7 ∉ R)
    (hdiv : (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p))
    (hlower : 1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)))
    (rho : ℚ) (hrho : 0 < rho) (hrho1 : rho ≤ 1) (beta : ℕ → ℚ)
    (hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p)
    (hupper : ∀ p ∈ R, beta p ≤ default_potential rho p)
    (hstep : ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c)
    (G F3 : Finset ℕ) (hGR : G ⊆ R)
    (hG3 : ∀ p ∈ G, 3 ∣ p + 1)
    (hGleaf : ∀ p ∈ G, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3)
    (hthree : ∀ p ∈ R, 3 ∣ p + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →
      p ∉ G → p ∉ F3 → beta p ≤ 1)
    (hF1 : ∀ p ∈ F3 \ G, 1 ≤ beta p)
    (h31 : 1 ≤ beta 31) (h127 : 1 ≤ beta 127) (h8191 : 1 ≤ beta 8191)
    (hcap : (∏ p ∈ G, beta p) * (∏ p ∈ F3 \ G, beta p) *
      beta 31 * beta 127 * beta 8191 * (32768 / 32767) <
        (1601 / 1000 : ℚ) * rho ^ 7) : False := by
  obtain ⟨L, hLR, hleaf, hcomplete, hforest⟩ :=
    forest_upper_of_divisibility hR hdiv rho hrho hrho1 beta hmajor hstep
  have hG := mandatory_three_roots_subset hcomplete hGR hG3 hGleaf
  have hroot := root_product_bound beta L G F3
    (fun p hp => (hR p (hLR hp)).1)
    (fun p hp => (hR p (hLR hp)).2.2)
    (fun p hp hpeq => h7 (hpeq ▸ hLR hp))
    hleaf
    (fun p hp => ⟨lt_of_lt_of_le (weighted_factor_pos hrho p) (hmajor p (hLR hp)),
      (hupper p (hLR hp)).trans (default_le_B hrho hrho1 (hR p (hLR hp)).1.two_le)⟩)
    hG (fun p hp hp3 hpG hpF => hthree p (hLR hp) hp3 (hleaf p hp) hpG hpF)
    hF1 h31 h127 h8191
  have hlowerq : (1601 / 1000 : ℚ) ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)) :=
    nat_ratio_le_abundance (fun p hp => (hR p hp).1.pos) (by decide) hlower
  have hthreshold : (1601 / 1000 : ℚ) * rho ^ 7 ≤ ∏ p ∈ L, beta p :=
    (mul_le_mul_of_nonneg_right hlowerq (pow_nonneg hrho.le 7)).trans hforest
  exact (not_lt_of_ge hthreshold) (hroot.trans_lt hcap)

end E11Forest

/- Source component: CaseGoal.lean -/

namespace E11Forest

/-- Uniform interface for a completely checked numerical exclusion case.
The inputs are precisely the structural and abundance hypotheses of the
registered finite-forest statement plus its stated case assumptions. -/
def NumericalCase (forbid core noSupplier : List ℕ) : Prop :=
  ∀ (b : ℕ) (R : Finset ℕ),
    (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p) →
    1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)) →
    (∀ p ∈ forbid, p ∉ R) →
    core.toFinset ⊆ R →
    (∀ p ∈ R, ∀ q ∈ noSupplier, ¬q ∣ p + 1) → False

end E11Forest
