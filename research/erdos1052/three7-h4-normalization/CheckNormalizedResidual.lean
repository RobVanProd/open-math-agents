import Mathlib


namespace OMA.RobThreeSeven

open scoped BigOperators

/-- The nine simple primes prescribed by the exponent-seven H4 branch. -/
def forcedCore : Finset ℕ := {5, 7, 11, 13, 23, 43, 137, 257, 547}

theorem forcedCore_subset {P : Finset ℕ}
    (hsix : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) : forcedCore ⊆ P := by
  intro p hp
  simp only [forcedCore, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h5
  · exact h7
  · exact hsix (by simp)
  · exact h13
  · exact hsix (by simp)
  · exact hsix (by simp)
  · exact hsix (by simp)
  · exact hsix (by simp)
  · exact hsix (by simp)

/-- Cancel the nine prescribed primes without dividing the binary source. -/
theorem normalized_balance {a : ℕ} {P : Finset ℕ}
    (hC : forcedCore ⊆ P)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    (2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ P \ forcedCore, (p + 1)) =
      2 ^ (a + 1) * 150345 * (∏ p ∈ P \ forcedCore, p) := by
  have hs := Finset.prod_sdiff (f := fun p : ℕ => p + 1) hC
  have hd := Finset.prod_sdiff (f := fun p : ℕ => p) hC
  norm_num [forcedCore] at hs hd
  rw [← hs, ← hd] at E
  norm_num [forcedCore]
  nlinarith only [E]

theorem three_not_dvd_binary {a : ℕ} (ha : Even a) : ¬ 3 ∣ 2 ^ a + 1 := by
  have hpow : 2 ^ a % 3 = 1 := by
    obtain ⟨k, rfl⟩ := ha
    rw [← two_mul k, pow_mul, Nat.pow_mod]
    norm_num
  intro hd
  have hzero := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, hpow] at hzero
  norm_num at hzero

theorem three_factorization_value {x k : ℕ} (hx : x ≠ 0)
    (hd : 3 ^ k ∣ x) (hu : ¬ 3 ^ (k + 1) ∣ x) : x.factorization 3 = k := by
  have lo := (Nat.prime_three.pow_dvd_iff_le_factorization hx).mp hd
  have hi := mt (Nat.prime_three.pow_dvd_iff_le_factorization hx).mpr hu
  omega

/-- The exact residual budget is two factors of three. -/
theorem residual_three_ledger {a : ℕ} {R : Finset ℕ}
    (ha : Even a) (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 3)
    (E : (2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 150345 * (∏ p ∈ R, p)) :
    ∑ p ∈ R, (p + 1).factorization 3 = 2 := by
  classical
  have hp0 : (∏ p ∈ R, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
  have hs0 : (∏ p ∈ R, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hfree : ¬ 3 ∣ ∏ p ∈ R, p := by
    intro h
    obtain ⟨p, hp, hd⟩ :=
      (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR p hp).1).mp hd
    exact (hR p hp).2 heq.symm
  have htwo (k : ℕ) : ¬ 3 ∣ 2 ^ k := by
    intro h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hb := Nat.factorization_eq_zero_of_not_dvd (three_not_dvd_binary ha)
  have hco : (150345 : ℕ).factorization 3 = 2 :=
    three_factorization_value (by decide) (by decide) (by decide)
  have h := congrArg (fun z : ℕ => z.factorization 3) E
  rw [Nat.factorization_mul (by positivity) hs0,
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) hp0,
    Nat.factorization_mul (by positivity) (by decide)] at h
  simp only [Finsupp.add_apply, hb, hco,
    Nat.factorization_eq_zero_of_not_dvd (htwo 18),
    Nat.factorization_eq_zero_of_not_dvd (htwo (a + 1)),
    Nat.factorization_eq_zero_of_not_dvd hfree, zero_add, add_zero] at h
  rw [Nat.factorization_prod_apply (fun p (_ : p ∈ R) => Nat.succ_ne_zero p)] at h
  exact h

theorem seed257_dvd {a : ℕ} (ha : a % 16 = 8) : 257 ∣ 2 ^ a + 1 := by
  have he : a = 8 * (2 * (a / 16) + 1) := by omega
  have ho : Odd (2 * (a / 16) + 1) := ⟨a / 16, rfl⟩
  have hd := ho.nat_add_dvd_pow_add_pow (2 ^ 8) 1
  rw [one_pow, ← pow_mul, ← he] at hd
  norm_num at hd
  exact hd

/-- Dividing the binary source by 257 removes its already supplied simple prime. -/
theorem normalized_quotient_balance {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8) (hC : forcedCore ⊆ P)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    ((2 ^ a + 1) / 257) * 2 ^ 18 * (∏ p ∈ P \ forcedCore, (p + 1)) =
      2 ^ (a + 1) * 585 * (∏ p ∈ P \ forcedCore, p) := by
  have hbal := normalized_balance hC E
  have hx : ((2 ^ a + 1) / 257) * 257 = 2 ^ a + 1 :=
    Nat.div_mul_cancel (seed257_dvd ha)
  rw [← hx] at hbal
  norm_num at hbal ⊢
  nlinarith only [hbal]

end OMA.RobThreeSeven


namespace OMA.RobThreeSeven

open scoped BigOperators

/-- A natural-valued finite sum equal to two has either one term equal to two,
or two distinct terms equal to one. Every remaining term vanishes. -/
theorem sum_eq_two_cases {s : Finset ℕ} {f : ℕ → ℕ}
    (hsum : ∑ p ∈ s, f p = 2) :
    (∃ p ∈ s, f p = 2 ∧ ∀ q ∈ s, q ≠ p → f q = 0) ∨
    (∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ f p = 1 ∧ f q = 1 ∧
      ∀ r ∈ s, r ≠ p → r ≠ q → f r = 0) := by
  classical
  have hnonzero : (∑ p ∈ s, f p) ≠ 0 := by omega
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnonzero
  have hsplit : (∑ r ∈ s.erase p, f r) + f p = 2 := by
    rw [Finset.sum_erase_add s f hp]
    exact hsum
  by_cases hp2 : f p = 2
  · left
    refine ⟨p, hp, hp2, ?_⟩
    intro q hq hqp
    have hqerase : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
    have hqle : f q ≤ ∑ r ∈ s.erase p, f r :=
      Finset.single_le_sum (fun r _ => Nat.zero_le (f r)) hqerase
    omega
  · have hp1 : f p = 1 := by omega
    have hrest : (∑ r ∈ s.erase p, f r) = 1 := by omega
    have hrest_nonzero : (∑ r ∈ s.erase p, f r) ≠ 0 := by omega
    obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest_nonzero
    have hsplitq : (∑ r ∈ (s.erase p).erase q, f r) + f q = 1 := by
      rw [Finset.sum_erase_add (s.erase p) f hq]
      exact hrest
    have hq1 : f q = 1 := by omega
    right
    refine ⟨p, hp, q, (Finset.mem_erase.mp hq).2, ?_, hp1, hq1, ?_⟩
    · exact (Finset.mem_erase.mp hq).1.symm
    · intro r hr hrp hrq
      have hrerase : r ∈ (s.erase p).erase q :=
        Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hr⟩⟩
      have hrle : f r ≤ ∑ t ∈ (s.erase p).erase q, f t :=
        Finset.single_le_sum (fun t _ => Nat.zero_le (f t)) hrerase
      omega

end OMA.RobThreeSeven

namespace OMA.RobThreeSeven

open scoped BigOperators

/-- The exact H4 balance realizes the two possible residual three-adic allocations.
The source exclusions and lower bound on a in H4 are not needed for this helper. -/
theorem normalized_residual {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hsix : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) :
    let R := P \ forcedCore
    ((2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 150345 * (∏ p ∈ R, p)) ∧
    (((2 ^ a + 1) / 257) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 585 * (∏ p ∈ R, p)) ∧
    (∑ p ∈ R, (p + 1).factorization 3 = 2) ∧
    ((∃ p ∈ R, (p + 1).factorization 3 = 2 ∧
        ∀ q ∈ R, q ≠ p → (q + 1).factorization 3 = 0) ∨
      (∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧
        (p + 1).factorization 3 = 1 ∧ (q + 1).factorization 3 = 1 ∧
        ∀ r ∈ R, r ≠ p → r ≠ q → (r + 1).factorization 3 = 0)) := by
  dsimp only
  have hC := forcedCore_subset hsix h5 h7 h13
  have hbal := normalized_balance hC E
  have heven : Even a := ⟨a / 2, by omega⟩
  have hR : ∀ p ∈ P \ forcedCore, p.Prime ∧ p ≠ 3 := by
    intro p hp
    have h := hP p (Finset.mem_sdiff.mp hp).1
    exact ⟨h.1, h.2.2⟩
  have hsum := residual_three_ledger heven hR hbal
  exact ⟨hbal, normalized_quotient_balance ha hC E, hsum, sum_eq_two_cases hsum⟩

end OMA.RobThreeSeven
#print axioms OMA.RobThreeSeven.normalized_balance
#print axioms OMA.RobThreeSeven.residual_three_ledger
#print axioms OMA.RobThreeSeven.normalized_quotient_balance
#print axioms OMA.RobThreeSeven.sum_eq_two_cases
#print axioms OMA.RobThreeSeven.normalized_residual
