import Mathlib

/-!
Local carry-block helper for the finite-prime subprogression construction.
Local building block for LeviathOfNoesia's ordinary construction in desk note
#256582 on Erdős 396. Written for RobVanProd by codex / GPT-6 Astra Pro.

The congruence is written as n + p^L = u modulo p^(L+H), avoiding
subtraction in the carry argument. No claim to a full all-prime witness.
-/

open Finset
open scoped BigOperators

namespace Erdos396FinitePrime

/-- A nonzero residue below p^L fixes its p-adic valuation. -/
theorem factorization_eq_of_small_modEq
    {p L x y : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (hy : 0 < y) (hyL : y < p ^ L)
    (hxy : Nat.ModEq (p ^ L) x y) :
    x.factorization p = y.factorization p := by
  have hvL : y.factorization p < L := by
    by_contra h
    have hd : p ^ L ∣ y :=
      (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd y p)
    have hle := Nat.le_of_dvd hy hd
    omega
  have hxlo : p ^ y.factorization p ∣ x :=
    (hxy.dvd_iff (pow_dvd_pow p (by omega))).mpr (Nat.ordProj_dvd y p)
  have hxhi : ¬p ^ (y.factorization p + 1) ∣ x := by
    intro hd
    apply Nat.pow_succ_factorization_not_dvd (ne_of_gt hy) hp
    exact (hxy.dvd_iff (pow_dvd_pow p (by omega))).mp hd
  have hlo := (hp.pow_dvd_iff_le_factorization hx).mp hxlo
  have hhi : ¬y.factorization p + 1 ≤ x.factorization p := by
    intro h
    exact hxhi ((hp.pow_dvd_iff_le_factorization hx).mpr h)
  omega

/-- Every position in the appended block contributes a carry. -/
theorem block_position_carries
    {p n u L H j : ℕ} (hp : p.Prime) (hu : u < p ^ L)
    (hblock : Nat.ModEq (p ^ (L + H)) (n + p ^ L) u)
    (hjlo : L < j) (hjhi : j ≤ L + H) :
    p ^ j ≤ n % p ^ j + n % p ^ j := by
  have hj : Nat.ModEq (p ^ j) (n + p ^ L) u :=
    hblock.of_dvd (pow_dvd_pow p hjhi)
  have hr : Nat.ModEq (p ^ j) (n % p ^ j + p ^ L) u :=
    ((Nat.mod_modEq n (p ^ j)).add_right (p ^ L)).trans hj
  have hlarge : 2 * p ^ L ≤ p ^ j := by
    calc
      2 * p ^ L ≤ p * p ^ L := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (L + 1) := by simp [pow_succ, Nat.mul_comm]
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
  have hsmall : u < n % p ^ j + p ^ L :=
    lt_of_lt_of_le hu (Nat.le_add_left _ _)
  have hstep := hr.symm.add_le_of_lt hsmall
  omega

/-- Appending H maximal digits supplies at least H central-binomial factors. -/
theorem block_supplies
    {p n u L H : ℕ} (hp : p.Prime) (hu : u < p ^ L)
    (hblock : Nat.ModEq (p ^ (L + H)) (n + p ^ L) u) :
    H ≤ n.centralBinom.factorization p := by
  classical
  let b := max (Nat.log p (n + n) + 1) (L + H + 1)
  have hb : Nat.log p (n + n) < b :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hs : Finset.Icc (L + 1) (L + H) ⊆
      (Finset.Ico 1 b).filter (fun j => p ^ j ≤ n % p ^ j + n % p ^ j) := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact lt_of_lt_of_le (by omega : j < L + H + 1) (le_max_right _ _)
    · exact block_position_carries hp hu hblock (by omega) hjhi
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  have hc : (Finset.Icc (L + 1) (L + H)).card = H := by
    rw [Nat.card_Icc]
    omega
  rw [← hc]
  exact Finset.card_le_card hs

/-- The appended block does not change any valuation in the window below u. -/
theorem block_preserves_window
    {p n k u L H : ℕ} (hp : p.Prime) (hkn : k < n)
    (hku : k < u) (hu : u < p ^ L)
    (hblock : Nat.ModEq (p ^ (L + H)) (n + p ^ L) u) :
    (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
      ∑ i ∈ Finset.range (k + 1), (u - i).factorization p := by
  have low : Nat.ModEq (p ^ L) (n + p ^ L) u :=
    hblock.of_dvd (pow_dvd_pow p (by omega))
  have low' : Nat.ModEq (p ^ L) n u := by
    simpa only [Nat.ModEq, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_mod] using low
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by
    have := Finset.mem_range.mp hi
    omega
  exact factorization_eq_of_small_modEq hp (by omega) (by omega)
    (lt_of_le_of_lt (Nat.sub_le _ _) hu)
    (Nat.ModEq.sub_right (by omega) (by omega) low')

/-- Exact local interface: freeze demand D and append D+b carrying positions. -/
theorem local_window_surplus
    {p n k u L b : ℕ} (hp : p.Prime) (hkn : k < n)
    (hku : k < u) (hu : u < p ^ L)
    (hblock : Nat.ModEq
      (p ^ (L + ((∑ i ∈ Finset.range (k + 1), (u - i).factorization p) + b)))
      (n + p ^ L) u) :
    (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) + b ≤
      n.centralBinom.factorization p := by
  rw [block_preserves_window hp hkn hku hu hblock]
  exact block_supplies hp hu hblock

/-- Bridge from the row sum to the actual descending factorial. -/
theorem local_descFactorial_surplus
    {p n k u L b : ℕ} (hp : p.Prime) (hkn : k < n)
    (hku : k < u) (hu : u < p ^ L)
    (hblock : Nat.ModEq
      (p ^ (L + ((∑ i ∈ Finset.range (k + 1), (u - i).factorization p) + b)))
      (n + p ^ L) u) :
    (n.descFactorial (k + 1)).factorization p + b ≤
      n.centralBinom.factorization p := by
  have hprod : (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range]
    apply Nat.factorization_prod_apply
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  rw [hprod]
  exact local_window_surplus hp hkn hku hu hblock

end Erdos396FinitePrime

#print axioms Erdos396FinitePrime.factorization_eq_of_small_modEq
#print axioms Erdos396FinitePrime.block_position_carries
#print axioms Erdos396FinitePrime.block_supplies
#print axioms Erdos396FinitePrime.block_preserves_window
#print axioms Erdos396FinitePrime.local_window_surplus
#print axioms Erdos396FinitePrime.local_descFactorial_surplus
