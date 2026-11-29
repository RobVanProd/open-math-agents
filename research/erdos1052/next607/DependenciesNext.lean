import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
Complete proved dependencies for the next 607 support lemma.
The four rational comparison declarations are copied unchanged from the
canonical ancestor at OMA commit016ec7d83e94f732d4ed89c524fc926fddf138cf.
They are due to the ancestor contributors, including @aroth01.
The shared wrappers and16447 certificate are copied from our already-checked
first support proof into fresh namespaces. No canonical declaration is
shadowed, and no imported proof is replaced by an assumption.
-/
namespace OMA.Rob257Next607.AncestorHelpers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP (pow_pos hz.pos e) E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

theorem table_close {m a0 : ℕ} {KK C Z KKb Zb : ℚ} (hm : a0 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z))
    (hKK0 : 0 ≤ KK) (hKK : KK ≤ KKb) (hC : 0 ≤ C) (hZ0 : 0 ≤ Z) (hZ : Z ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ a0 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z) ≤ (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hZ hC) (mul_nonneg hC hZ0) _
    · exact mul_le_mul (by linarith) hKK hKK0 (by positivity)
    · exact mul_nonneg (by positivity) (hKK0.trans hKK)
  linarith

end OMA.Rob257Next607.AncestorHelpers

namespace OMA.Rob257Next607.Shared

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.Rob257Next607.AncestorHelpers

theorem facts257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ p' ∈ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬c*c ∣ p+1) := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨hc, _, hu, _, _, hs, _, _⟩ := facts hP hK E
  exact ⟨fun c hcp hc2 hcz => hc c hcp hc2 (by simpa using hcz),
    fun c hcp hc2 hcz => hu c hcp hc2 (by simpa using hcz),
    fun c hcp hc2 hcz => hs c hcp hc2 (by simpa using hcz)⟩

theorem successor_cases {p c K : ℕ} {S U : Finset ℕ}
    (hp : p.Prime) (hd : c ∣ p + 1)
    (havoid : ∀ r ∈ S, ¬ r ∣ p + 1)
    (hsq : ¬ c * c ∣ p + 1)
    (htable : ∀ t : Fin K, (c * (t : ℕ) - 1).Prime →
      (∀ r ∈ S, ¬ r ∣ c * (t : ℕ)) → ¬ c * c ∣ c * (t : ℕ) →
      c * (t : ℕ) - 1 ∈ U) : p ∈ U ∨ c * K - 1 ≤ p := by
  obtain ⟨t, ht⟩ := hd
  have he : c * t - 1 = p := by omega
  by_cases htk : t < K
  · left
    have h := htable ⟨t, htk⟩ (he.symm ▸ hp)
      (fun r hr => ht ▸ havoid r hr) (ht ▸ hsq)
    simpa only [he] using h
  · right
    have hmul : c * K ≤ c * t := Nat.mul_le_mul_left c (by omega)
    omega

theorem min_avoids {p c : ℕ} {S : Finset ℕ}
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < c) :
    ∀ r ∈ S, ¬ r ∣ p + 1 := by
  intro r hr hd
  obtain ⟨hrp, hr2, hr257, hrc⟩ := hS r hr
  exact (not_le_of_gt hrc) (hmin r hrp hr2 hr257 hd)

theorem low_from_core {m e : ℕ} {P S : Finset ℕ} {b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (hb : 0 < b)
    (hnum : 2 ≤ (1 + 1 / (b : ℚ)) * ∏ p ∈ S, (1 + 1 / (p : ℚ))) :
    ∀ p ∈ P, p ≤ b → p ∈ S := by
  intro p hp hpb
  by_contra hn
  apply lower_kill hP (by norm_num : Nat.Prime 257) E (S := insert p S)
  · exact Finset.insert_subset hp hS
  · rw [Finset.prod_insert hn]
    have hpq : (0 : ℚ) < p := by exact_mod_cast (hP p hp).1.pos
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb
    have hpbq : (p : ℚ) ≤ b := by exact_mod_cast hpb
    have hi : 1 / (b : ℚ) ≤ 1 / (p : ℚ) := by
      rw [div_le_div_iff₀ hbq hpq]
      simpa using hpbq
    have hprod : 0 ≤ ∏ q ∈ S, (1 + 1 / (q : ℚ)) := by positivity
    exact hnum.trans (mul_le_mul_of_nonneg_right (by linarith) hprod)

theorem avoid_from_support {p c b : ℕ} {P F S U : Finset ℕ}
    (hclosed : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → r ∈ P)
    (hlow : ∀ r ∈ P, r ≤ b → r ∈ F)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r)
    (hused : ∀ r ∈ U, ¬ r ∣ p + 1)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ b ∧
      (r < c ∨ r ∉ F ∨ r ∈ U)) :
    ∀ r ∈ S, ¬ r ∣ p + 1 := by
  intro r hr hd
  obtain ⟨hrp, hr2, hr257, hrb, hralt⟩ := hS r hr
  rcases hralt with hrc | hrF | hrU
  · exact (not_le_of_gt hrc) (hmin r hrp hr2 hr257 hd)
  · exact hrF (hlow r (hclosed r hrp hr2 hr257 hd) hrb)
  · exact hused r hrU hd

end OMA.Rob257Next607.Shared

namespace OMA.Rob257Next607.Shared

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem successor16447_ge200001 {p : ℕ} (hp : p.Prime) (hd : 16447 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 16447 ≤ r)
    (hsq : ¬ 16447 * 16447 ∣ p + 1) : 200001 ≤ p := by
  let S : Finset ℕ := {3, 5, 7, 11}
  have hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 16447 := by
    decide +kernel
  have hav : ∀ r ∈ S, ¬ r ∣ p + 1 := min_avoids hmin hS
  have table : ∀ t : Fin 13,
      (∀ r ∈ S, ¬ r ∣ 16447 * (t : ℕ)) →
      ¬ 16447 * 16447 ∣ 16447 * (t : ℕ) → ¬ (16447 * (t : ℕ) - 1).Prime := by
    have hq : ∀ t : Fin 13, (∀ r ∈ S, ¬ r ∣ 16447 * (t : ℕ)) →
        ¬ 16447 * 16447 ∣ 16447 * (t : ℕ) →
        (t : ℕ) ∈ ({1, 2, 4, 8} : Finset ℕ) := by decide +kernel
    intro t ha hs hp
    have ht := hq t ha hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with heq | heq | heq | heq
    all_goals rw [heq] at hp
    all_goals norm_num at hp
  rcases successor_cases (c := 16447) (K := 13) (S := S) (U := ∅)
      hp hd hav hsq (fun t ht ha hs => False.elim (table t ha hs ht)) with h | h
  · exact False.elim ((Finset.notMem_empty p) h)
  · omega

end OMA.Rob257Next607.Shared
