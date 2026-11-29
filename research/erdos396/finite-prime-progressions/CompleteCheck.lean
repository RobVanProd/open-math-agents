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


namespace Erdos396FinitePrime

open scoped BigOperators

/-- Refine any positive-modulus progression to pay an arbitrary surplus at one
prime. The carry block is compatible even when the old modulus contains p.
This is the CRT part of LeviathOfNoesia's construction in desk note 256582. -/
theorem one_prime_refinement (p k b r M : ℕ) (hp : p.Prime) (hM : 0 < M) :
    ∃ A d : ℕ, k < A ∧ r ≤ A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
      ∀ n : ℕ, A ≤ n → Nat.ModEq d n A →
        (n.descFactorial (k + 1)).factorization p + b ≤
          n.centralBinom.factorization p := by
  classical
  let u := r + M * (k + 1)
  have hku : k < u := by
    dsimp [u]
    nlinarith
  have hur : Nat.ModEq M u r := by
    simp [u, Nat.ModEq]
  let L := max M u
  have hLpow : L < p ^ L := Nat.lt_pow_self hp.one_lt
  have hMpow : M < p ^ L := (le_max_left M u).trans_lt hLpow
  have hupow : u < p ^ L := (le_max_right M u).trans_lt hLpow
  let D := ∑ i ∈ Finset.range (k + 1), (u - i).factorization p
  let H := D + b
  let E := L + H
  have hLE : L ≤ E := by dsimp [E]; omega
  have hpLE : p ^ L ≤ p ^ E := Nat.pow_le_pow_right hp.pos hLE
  let g := Nat.gcd M (p ^ E)
  have hgM : g ∣ M := Nat.gcd_dvd_left _ _
  have hgpE : g ∣ p ^ E := Nat.gcd_dvd_right _ _
  obtain ⟨t, _, hgt⟩ := (Nat.dvd_prime_pow hp).mp hgpE
  have hgtL : p ^ t < p ^ L := by
    rw [← hgt]
    exact (Nat.le_of_dvd hM hgM).trans_lt hMpow
  have htL : t ≤ L :=
    Nat.le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hgtL)
  have hgpL : g ∣ p ^ L := by
    rw [hgt]
    exact pow_dvd_pow p htL
  let R := u + p ^ E - p ^ L
  have hRsum : R + p ^ L = u + p ^ E := by
    dsimp [R]
    exact Nat.sub_add_cancel (hpLE.trans (Nat.le_add_left _ _))
  have hRug : Nat.ModEq g R u := by
    have hcancel : Nat.ModEq g (p ^ L) (p ^ E) :=
      hgpL.modEq_zero_nat.trans hgpE.zero_modEq_nat
    have hsum : Nat.ModEq g (R + p ^ L) (u + p ^ E) :=
      congrArg (fun x : ℕ => x % g) hRsum
    exact hcancel.add_right_cancel hsum
  have hcompatible : Nat.ModEq (Nat.gcd M (p ^ E)) r R :=
    (hur.of_dvd hgM).symm.trans hRug.symm
  obtain ⟨n₀, hn₀M, hn₀p⟩ :=
    Nat.chineseRemainder' (n := M) (m := p ^ E) (a := r) (b := R) hcompatible
  let d := M * p ^ E
  have hd : 0 < d := Nat.mul_pos hM (pow_pos hp.pos _)
  have hMd : M ∣ d := ⟨p ^ E, rfl⟩
  have hpd : p ^ E ∣ d := ⟨M, by dsimp [d]; ring⟩
  let A := n₀ + d * (k + r + 1)
  have hmul : k + r + 1 ≤ d * (k + r + 1) := by
    calc
      k + r + 1 = 1 * (k + r + 1) := by omega
      _ ≤ d * (k + r + 1) := Nat.mul_le_mul_right _ (by omega)
  have hkA : k < A := by dsimp [A]; omega
  have hrA : r ≤ A := by dsimp [A]; omega
  have hA₀ : Nat.ModEq d A n₀ := by
    simp [A, Nat.ModEq]
  have hAM : Nat.ModEq M A r := (hA₀.of_dvd hMd).trans hn₀M
  have hAp : Nat.ModEq (p ^ E) A R := (hA₀.of_dvd hpd).trans hn₀p
  have hRblock : Nat.ModEq (p ^ E) (R + p ^ L) u := by
    simp only [Nat.ModEq, hRsum, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_mod]
  refine ⟨A, d, hkA, hrA, hd, hMd, hAM, ?_⟩
  intro n hn hmod
  have hnp : Nat.ModEq (p ^ E) n R := (hmod.of_dvd hpd).trans hAp
  have hblock : Nat.ModEq (p ^ E) (n + p ^ L) u :=
    (hnp.add_right (p ^ L)).trans hRblock
  apply local_descFactorial_surplus hp (hkA.trans_le hn) hku hupow
  simpa only [E, H, D] using hblock

end Erdos396FinitePrime

namespace Erdos396FinitePrime

open scoped BigOperators

/-- A fixed finite collection of prime demands can be paid on a subprogression
of any prescribed positive-modulus progression. The stronger congruence form
makes successive refinements preserve all earlier demands. -/
theorem finite_prime_progression_aux (S : Finset ℕ) :
    ∀ k b r M : ℕ, 0 < M → (∀ p ∈ S, p.Prime) →
      ∃ A d : ℕ, k < A ∧ r ≤ A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
        ∀ n : ℕ, A ≤ n → Nat.ModEq d n A →
          ∀ p ∈ S, (n.descFactorial (k + 1)).factorization p + b ≤
            n.centralBinom.factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro k b r M hM _
      let A := r + M * (k + 1)
      have hlarge : k < A := by dsimp [A]; nlinarith
      refine ⟨A, M, hlarge, ?_, hM, dvd_rfl, ?_, ?_⟩
      · dsimp [A]
        omega
      · simp [A, Nat.ModEq]
      · intro n hn hmod p hp
        simp at hp
  | @insert p S hp ih =>
      intro k b r M hM hprime
      have hpprime : p.Prime := hprime p (Finset.mem_insert_self _ _)
      have hS : ∀ q ∈ S, q.Prime :=
        fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      obtain ⟨A, d, hkA, hrA, hd, hMd, hAr, hold⟩ := ih k b r M hM hS
      obtain ⟨B, e, hkB, hAB, he, hde, hBA, hnew⟩ :=
        one_prime_refinement p k b A d hpprime hd
      refine ⟨B, e, hkB, hrA.trans hAB, he, hMd.trans hde,
        (hBA.of_dvd hMd).trans hAr, ?_⟩
      intro n hn hmod q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hnew n hn hmod
      · exact hold n (hAB.trans hn) ((hmod.of_dvd hde).trans hBA) q hq

/-- Every prescribed progression contains a positive subprogression paying
an arbitrary fixed surplus at every prime in a fixed finite set. -/
theorem finite_prime_progression (k r M b : ℕ) (S : Finset ℕ)
    (hM : 0 < M) (hS : ∀ p ∈ S, p.Prime) :
    ∃ A d : ℕ, k < A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
      ∀ t p : ℕ, p ∈ S →
        ((A + d * t).descFactorial (k + 1)).factorization p + b ≤
          (A + d * t).centralBinom.factorization p := by
  obtain ⟨A, d, hk, _, hd, hMd, hAr, hpay⟩ :=
    finite_prime_progression_aux S k b r M hM hS
  refine ⟨A, d, hk, hd, hMd, hAr, ?_⟩
  intro t p hp
  apply hpay (A + d * t) (by omega) ?_ p hp
  simp [Nat.ModEq]

end Erdos396FinitePrime
#print axioms Erdos396FinitePrime.factorization_eq_of_small_modEq
#print axioms Erdos396FinitePrime.block_position_carries
#print axioms Erdos396FinitePrime.block_supplies
#print axioms Erdos396FinitePrime.block_preserves_window
#print axioms Erdos396FinitePrime.local_window_surplus
#print axioms Erdos396FinitePrime.local_descFactorial_surplus
#print axioms Erdos396FinitePrime.one_prime_refinement
#print axioms Erdos396FinitePrime.finite_prime_progression_aux
#print axioms Erdos396FinitePrime.finite_prime_progression
