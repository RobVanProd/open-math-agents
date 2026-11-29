import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# A further support condition in the 3967-only 607 branch

This file contains the complete proofs, importing the real canonical ancestor.
It proves a conditional support restriction, not the remaining exponent bound.
The assembly record records every component and source hash. Source attribution
is retained beside the reused proofs.
-/

/- BEGIN COMPONENT: DependenciesNext.lean -/
/-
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

#print axioms OMA.Rob257Next607.Shared.successor16447_ge200001

/- BEGIN COMPONENT: FiniteNext607.lean -/
/-
Finite successor certificates for the next 3967-only 607 support refinement.
The block method reuses our checked first support proof; all new finite
propositions retain full kernel-checkable proof bodies.
-/
namespace OMA.Rob257Next607

def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967}

def avoid223 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 227, 229, 233, 239, 241, 251, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid223_spec : ∀ r ∈ avoid223, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r ≤ 5056 ∧ (r < 223 ∨ r ∉ core ∨ r ∈ (∅ : Finset ℕ)) := by
  simp only [avoid223, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

private lemma guard223_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 223 * (0 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block1 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block1 : ∀ u : Fin 64,
    (64 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ), ¬ r ∣ 223 * (64 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (64 + (u : ℕ)) →
    64 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block2 : ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block2 : ∀ u : Fin 64,
    (128 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 23, 37, 41, 43, 47, 67, 71, 73, 79, 83, 89} : Finset ℕ), ¬ r ∣ 223 * (128 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (128 + (u : ℕ)) →
    128 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block3 : ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block3 : ∀ u : Fin 64,
    (192 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 53, 59, 61, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ¬ r ∣ 223 * (192 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (192 + (u : ℕ)) →
    192 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block4 : ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block4 : ∀ u : Fin 64,
    (256 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 19, 37, 67, 71, 73, 79, 131, 137, 139, 149, 151, 157} : Finset ℕ), ¬ r ∣ 223 * (256 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (256 + (u : ℕ)) →
    256 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block5 : ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block5 : ∀ u : Fin 64,
    (320 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 23, 41, 43, 47, 83, 89, 163, 167, 173, 179, 181, 191} : Finset ℕ), ¬ r ∣ 223 * (320 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (320 + (u : ℕ)) →
    320 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block6 : ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block6 : ∀ u : Fin 64,
    (384 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 53, 97, 101, 103, 107, 109, 193, 197, 199, 211} : Finset ℕ), ¬ r ∣ 223 * (384 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (384 + (u : ℕ)) →
    384 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block7 : ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block7 : ∀ u : Fin 64,
    (448 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 29, 31, 59, 61, 113, 127, 227, 229, 233, 239, 241, 251} : Finset ℕ), ¬ r ∣ 223 * (448 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (448 + (u : ℕ)) →
    448 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block8 : ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block8 : ∀ u : Fin 64,
    (512 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 17, 67, 71, 131, 137, 139, 263, 269, 271, 277, 281, 283} : Finset ℕ), ¬ r ∣ 223 * (512 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (512 + (u : ℕ)) →
    512 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block9 : ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block9 : ∀ u : Fin 64,
    (576 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 37, 73, 79, 149, 151, 157, 293, 307, 311, 313, 317} : Finset ℕ), ¬ r ∣ 223 * (576 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (576 + (u : ℕ)) →
    576 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block10 : ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block10 : ∀ u : Fin 64,
    (640 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 41, 43, 83, 163, 167, 173, 331, 337, 347, 349} : Finset ℕ), ¬ r ∣ 223 * (640 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (640 + (u : ℕ)) →
    640 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block11 : ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block11 : ∀ u : Fin 64,
    (704 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 23, 47, 89, 179, 181, 191, 353, 359, 367, 373, 379, 383} : Finset ℕ), ¬ r ∣ 223 * (704 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (704 + (u : ℕ)) →
    704 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block12 : ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block12 : ∀ u : Fin 64,
    (768 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 97, 101, 103, 193, 197, 199, 389, 397, 401, 409} : Finset ℕ), ¬ r ∣ 223 * (768 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (768 + (u : ℕ)) →
    768 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block13 : ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block13 : ∀ u : Fin 64,
    (832 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 19, 53, 107, 109, 211, 419, 421, 431, 433, 439, 443} : Finset ℕ), ¬ r ∣ 223 * (832 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (832 + (u : ℕ)) →
    832 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

private lemma guard223_block14 : ({7} : Finset ℕ) ⊆ avoid223 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223_block14 : ∀ u : Fin 1,
    (896 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({7} : Finset ℕ), ¬ r ∣ 223 * (896 + (u : ℕ))) →
    ¬ 223 * 223 ∣ 223 * (896 + (u : ℕ)) →
    896 + (u : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify223 : ∀ t : Fin 897, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 514} : Finset ℕ) := by
  intro t heven ha hs
  by_cases h0 : (t : ℕ) < 64
  · have hu : (t : ℕ) - 0 < 64 := by omega
    have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
    have h := classify223_block0 ⟨(t : ℕ) - 0, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block0 hr)) hs
  by_cases h1 : (t : ℕ) < 128
  · have hu : (t : ℕ) - 64 < 64 := by omega
    have heq : 64 + ((t : ℕ) - 64) = (t : ℕ) := by omega
    have h := classify223_block1 ⟨(t : ℕ) - 64, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block1 hr)) hs
  by_cases h2 : (t : ℕ) < 192
  · have hu : (t : ℕ) - 128 < 64 := by omega
    have heq : 128 + ((t : ℕ) - 128) = (t : ℕ) := by omega
    have h := classify223_block2 ⟨(t : ℕ) - 128, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block2 hr)) hs
  by_cases h3 : (t : ℕ) < 256
  · have hu : (t : ℕ) - 192 < 64 := by omega
    have heq : 192 + ((t : ℕ) - 192) = (t : ℕ) := by omega
    have h := classify223_block3 ⟨(t : ℕ) - 192, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block3 hr)) hs
  by_cases h4 : (t : ℕ) < 320
  · have hu : (t : ℕ) - 256 < 64 := by omega
    have heq : 256 + ((t : ℕ) - 256) = (t : ℕ) := by omega
    have h := classify223_block4 ⟨(t : ℕ) - 256, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block4 hr)) hs
  by_cases h5 : (t : ℕ) < 384
  · have hu : (t : ℕ) - 320 < 64 := by omega
    have heq : 320 + ((t : ℕ) - 320) = (t : ℕ) := by omega
    have h := classify223_block5 ⟨(t : ℕ) - 320, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block5 hr)) hs
  by_cases h6 : (t : ℕ) < 448
  · have hu : (t : ℕ) - 384 < 64 := by omega
    have heq : 384 + ((t : ℕ) - 384) = (t : ℕ) := by omega
    have h := classify223_block6 ⟨(t : ℕ) - 384, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block6 hr)) hs
  by_cases h7 : (t : ℕ) < 512
  · have hu : (t : ℕ) - 448 < 64 := by omega
    have heq : 448 + ((t : ℕ) - 448) = (t : ℕ) := by omega
    have h := classify223_block7 ⟨(t : ℕ) - 448, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block7 hr)) hs
  by_cases h8 : (t : ℕ) < 576
  · have hu : (t : ℕ) - 512 < 64 := by omega
    have heq : 512 + ((t : ℕ) - 512) = (t : ℕ) := by omega
    have h := classify223_block8 ⟨(t : ℕ) - 512, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block8 hr)) hs
  by_cases h9 : (t : ℕ) < 640
  · have hu : (t : ℕ) - 576 < 64 := by omega
    have heq : 576 + ((t : ℕ) - 576) = (t : ℕ) := by omega
    have h := classify223_block9 ⟨(t : ℕ) - 576, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block9 hr)) hs
  by_cases h10 : (t : ℕ) < 704
  · have hu : (t : ℕ) - 640 < 64 := by omega
    have heq : 640 + ((t : ℕ) - 640) = (t : ℕ) := by omega
    have h := classify223_block10 ⟨(t : ℕ) - 640, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block10 hr)) hs
  by_cases h11 : (t : ℕ) < 768
  · have hu : (t : ℕ) - 704 < 64 := by omega
    have heq : 704 + ((t : ℕ) - 704) = (t : ℕ) := by omega
    have h := classify223_block11 ⟨(t : ℕ) - 704, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block11 hr)) hs
  by_cases h12 : (t : ℕ) < 832
  · have hu : (t : ℕ) - 768 < 64 := by omega
    have heq : 768 + ((t : ℕ) - 768) = (t : ℕ) := by omega
    have h := classify223_block12 ⟨(t : ℕ) - 768, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block12 hr)) hs
  by_cases h13 : (t : ℕ) < 896
  · have hu : (t : ℕ) - 832 < 64 := by omega
    have heq : 832 + ((t : ℕ) - 832) = (t : ℕ) := by omega
    have h := classify223_block13 ⟨(t : ℕ) - 832, hu⟩
    rw [heq] at h
    exact h heven (fun r hr => ha r (guard223_block13 hr)) hs
  have hu : (t : ℕ) - 896 < 1 := by omega
  have heq : 896 + ((t : ℕ) - 896) = (t : ℕ) := by omega
  have h := classify223_block14 ⟨(t : ℕ) - 896, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard223_block14 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table223 : ∀ t : Fin 897,
    (∀ r ∈ avoid223, ¬ r ∣ 223 * (t : ℕ)) →
    ¬ 223 * 223 ∣ 223 * (t : ℕ) →
    (223 * (t : ℕ) - 1).Prime →
    223 * (t : ℕ) - 1 ∈ ({1783} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify223 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid3967 : Finset ℕ := {3, 5, 7, 11, 13}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid3967_spec : ∀ r ∈ avoid3967, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 3967 := by
  simp only [avoid3967, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

private lemma guard3967_block0 : ({3, 5, 7, 11, 13} : Finset ℕ) ⊆ avoid3967 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify3967_block0 : ∀ u : Fin 32,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13} : Finset ℕ), ¬ r ∣ 3967 * (0 + (u : ℕ))) →
    ¬ 3967 * 3967 ∣ 3967 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify3967 : ∀ t : Fin 32, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid3967, ¬ r ∣ 3967 * (t : ℕ)) →
    ¬ 3967 * 3967 ∣ 3967 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 32 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify3967_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard3967_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table3967 : ∀ t : Fin 32,
    (∀ r ∈ avoid3967, ¬ r ∣ 3967 * (t : ℕ)) →
    ¬ 3967 * 3967 ∣ 3967 * (t : ℕ) →
    (3967 * (t : ℕ) - 1).Prime →
    3967 * (t : ℕ) - 1 ∈ ({7933} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify3967 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid607 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid607_spec : ∀ r ∈ avoid607, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 607 := by
  simp only [avoid607, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num [core]

private lemma guard607_block0 : ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) ⊆ avoid607 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607_block0 : ∀ u : Fin 64,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ), ¬ r ∣ 607 * (0 + (u : ℕ))) →
    ¬ 607 * 607 ∣ 607 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify607 : ∀ t : Fin 64, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4, 8, 16, 32} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 64 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify607_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard607_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table607 : ∀ t : Fin 64,
    (∀ r ∈ avoid607, ¬ r ∣ 607 * (t : ℕ)) →
    ¬ 607 * 607 ∣ 607 * (t : ℕ) →
    (607 * (t : ℕ) - 1).Prime →
    607 * (t : ℕ) - 1 ∈ ({1213, 19423} : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify607 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht | ht | ht | ht
  all_goals norm_num [ht] at hp
  all_goals norm_num [ht]

def avoid19423 : Finset ℕ := {3}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma avoid19423_spec : ∀ r ∈ avoid19423, r.Prime ∧ r ≠ 2 ∧ r ≠ 257 ∧ r < 19423 := by
  simp only [avoid19423, Finset.mem_singleton, forall_eq]
  norm_num [core]

private lemma guard19423_block0 : ({3} : Finset ℕ) ⊆ avoid19423 := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423_block0 : ∀ u : Fin 8,
    (0 + (u : ℕ)) % 2 = 0 →
    (∀ r ∈ ({3} : Finset ℕ), ¬ r ∣ 19423 * (0 + (u : ℕ))) →
    ¬ 19423 * 19423 ∣ 19423 * (0 + (u : ℕ)) →
    0 + (u : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private lemma classify19423 : ∀ t : Fin 8, (t : ℕ) % 2 = 0 →
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (t : ℕ) ∈ ({2, 4} : Finset ℕ) := by
  intro t heven ha hs
  have hu : (t : ℕ) - 0 < 8 := by omega
  have heq : 0 + ((t : ℕ) - 0) = (t : ℕ) := by omega
  have h := classify19423_block0 ⟨(t : ℕ) - 0, hu⟩
  rw [heq] at h
  exact h heven (fun r hr => ha r (guard19423_block0 hr)) hs

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma table19423 : ∀ t : Fin 8,
    (∀ r ∈ avoid19423, ¬ r ∣ 19423 * (t : ℕ)) →
    ¬ 19423 * 19423 ∣ 19423 * (t : ℕ) →
    (19423 * (t : ℕ) - 1).Prime →
    19423 * (t : ℕ) - 1 ∈ (∅ : Finset ℕ) := by
  intro t ha hs hp
  have heven : (t : ℕ) % 2 = 0 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have ht := classify19423 t heven ha hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht
  all_goals norm_num [ht] at hp

end OMA.Rob257Next607

#print axioms OMA.Rob257Next607.table223
#print axioms OMA.Rob257Next607.table3967
#print axioms OMA.Rob257Next607.table607
#print axioms OMA.Rob257Next607.table19423

/- BEGIN COMPONENT: TailsNext.lean -/
/-
# A stronger257 leaf tail for the607 branch

This is a separate helper; the previously checked support proof is unchanged.
The geometric product estimates `tail_bound`, `fiber_bound`, and `zleaf_bound`
are @adammcarter's actual imported ancestor lemmas. `weighted_remove` below
copies the completed Rob257H1 helper, whose exceptional-leaf separation follows
@aroth01's merged reductions. @wtho704's checked note231700 identified the
one257 tail after dyadic exponent21. The finite omissions here are certified
with explicit proper divisors, independently audited in next607/audit.
-/

namespace OMA.Rob257Next607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped BigOperators

abbrev tailB (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def baseRoots : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 4111, 16447}
def extraRoots : Finset ℕ := {263167, 524287, 528391, 2113567, 16842751}
def allRoots : Finset ℕ := baseRoots ∪ extraRoots

def mersenneRoots : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}
def fermatRoots : Finset ℕ := {4111, 16447, 263167, 528391, 2113567, 16842751}

/-- The unweighted remainder after the thirteen explicit roots. -/
def remainingTailConstant : ℚ :=
  ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
    (538968064 / 538968062) *
    (((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
    (((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
    ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3))

/-- Only the original eight roots retain arbitrary weights; the five larger
roots get the generic bound B. -/
def tailConstant : ℚ :=
  tailB 263167 * tailB 524287 * tailB 528391 * tailB 2113567 * tailB 16842751 *
    remainingTailConstant

/-- Remove a finite list of exceptional weights before applying a tail estimate. -/
theorem weighted_remove {L E : Finset ℕ} {β : ℕ → ℚ} {b : ℚ}
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hE : ∀ x ∈ E, 1 ≤ β x)
    (htail : ∏ x ∈ L.filter (fun x => x ∉ E),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ b) :
    ∏ x ∈ L, β x ≤ (∏ x ∈ E, β x) * b := by
  classical
  have hsmall : ∏ x ∈ L.filter (fun x => x ∈ E), β x ≤ ∏ x ∈ E, β x := by
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hE x hx)
  have hlarge : ∏ x ∈ L.filter (fun x => x ∉ E), β x ≤ b :=
    (Finset.prod_le_prod
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans htail
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => x ∈ E)]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hE x hx))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem mersenne_small_next (k : ℕ) (hhi : k ≤ 30)
    (hp : (2 ^ k - 1).Prime) : 2 ^ k - 1 ∈ mersenneRoots := by
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · norm_num [mersenneRoots]
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 15)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 63)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 255)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 511)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1023)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 23) (n := 2047)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4095)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16383)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 32767)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 65535)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 262143)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1048575)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 2097151)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4194303)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 47) (n := 8388607)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16777215)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 31) (n := 33554431)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 67108863)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 134217727)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 268435455)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 233) (n := 536870911)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1073741823)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem one_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 21)
    (hp : (2 ^ k * 257 - 1).Prime) : 2 ^ k * 257 - 1 ∈ ({4111, 16447, 263167, 16842751} : Finset ℕ) := by
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 513)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 1027)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 2055)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 8223)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 32895)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 65791)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 131583)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 526335)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 29) (n := 1052671)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 2105343)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 4210687)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 8421375)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 33685503)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 67371007)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 134742015)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 23) (n := 269484031)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 538968063)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem two_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 14)
    (hp : (2 ^ k * 257 ^ 2 - 1).Prime) : 2 ^ k * 257 ^ 2 - 1 ∈ ({528391, 2113567} : Finset ℕ) := by
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 132097)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 264195)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1056783)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4227135)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 8454271)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16908543)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 41) (n := 33817087)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 67634175)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 743) (n := 135268351)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 270536703)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 541073407)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1082146815)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem three_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 6) :
    ¬ (2 ^ k * 257 ^ 3 - 1).Prime := by
  intro hp
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 33949185)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 223) (n := 67898371)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 135796743)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 271593487)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 543186975)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 1086373951)
      (by norm_num) (by norm_num) (by norm_num)) hp)

/-- Reindex a fixed odd-power fiber after its finite initial segment. -/
private theorem shifted_fiber {u s : ℕ} (hu : 3 ≤ u) (L : Finset ℕ)
    (hL : ∀ x ∈ L, ∃ k, s < k ∧ x + 1 = 2 ^ k * u) :
    ∏ x ∈ L, tailB x ≤
      ((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2) := by
  apply fiber_bound
    (hu.trans (Nat.le_mul_of_pos_left u (pow_pos (by norm_num) s))) L
  intro x hx
  obtain ⟨k, hk, he⟩ := hL x hx
  refine ⟨k - s, by omega, ?_⟩
  rw [he, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-- After the seven displayed Mersenne leaves, every exponent is at least31. -/
theorem mersenne_remainder_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime)
    (hform : ∀ x ∈ L, ∃ k, x + 1 = 2 ^ k)
    (hskip : ∀ x ∈ L, x ∉ mersenneRoots) :
    ∏ x ∈ L, tailB x ≤ (2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4) := by
  classical
  have hge : ∀ x ∈ L, 2147483647 ≤ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hform x hx
    have he : x = 2 ^ k - 1 := by omega
    have h31 : 31 ≤ k := by
      by_contra! hlt
      apply hskip x hx
      rw [he]
      exact mersenne_small_next k (by omega) (he ▸ hLp x hx)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h31
    norm_num at hpow
    omega
  have hgap : ∀ x ∈ L, ∀ y ∈ L, x < y → 2 * x + 1 ≤ y := by
    intro x hx y hy hxy
    obtain ⟨k, hk⟩ := hform x hx
    obtain ⟨j, hj⟩ := hform y hy
    have hkj : k < j := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega)
    rw [pow_succ] at hpow
    omega
  have h := tail_bound L.card L 2147483647 rfl (by decide) hge hgap
  norm_num at h ⊢
  exact h

/- The remaining257 leaves split into three fixed-power fibers and powers≥4.
The finite omissions are certified by the explicit divisor lemmas above. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem fermat_remainder_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hdiv : ∀ x ∈ L, 257 ∣ x + 1)
    (hskip : ∀ x ∈ L, x ∉ fermatRoots) :
    ∏ x ∈ L, tailB x ≤
      ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3)) *
        ((((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
          ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
            (538968064 / 538968062))) := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 257 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L,
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := x + 1) (z := 257) (by omega) (hleaf x hx)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hx).1.odd_of_ne_two (hLp x hx).2
      have hzo : Odd (257 ^ j) := Odd.pow (hz.odd_of_ne_two (by decide))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      have hxz := hdiv x hx
      rw [hkj] at hxz
      exact hzpow k hxz
  choose! K J hKJ using hform
  let T := L.filter (fun x => ¬ 4 ≤ J x)
  let U := T.filter (fun x => J x ≠ 3)
  have hTsub : T ⊆ L := Finset.filter_subset _ _
  have hUsub : U ⊆ L := (Finset.filter_subset _ _).trans hTsub
  have hn : ∀ S : Finset ℕ, S ⊆ L → (0 : ℚ) ≤ ∏ x ∈ S, tailB x :=
    fun S hS => Finset.prod_nonneg fun x hx =>
      B_nonneg (hLp x (hS hx)).1.one_lt.le
  have h4 : ∏ x ∈ L.filter (fun x => 4 ≤ J x), tailB x ≤
      (257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 257) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxL, hJ4⟩ := Finset.mem_filter.mp hx
    exact ⟨K x, J x, (hKJ x hxL).1, hJ4, (hKJ x hxL).2.2⟩
  have h3 : ∏ x ∈ T.filter (fun x => J x = 3), tailB x ≤
      ((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2) := by
    have h := shifted_fiber (u := 257 ^ 3) (s := 6) (by norm_num)
      (T.filter (fun x => J x = 3)) (fun x hx => by
        obtain ⟨hxT, hJ3⟩ := Finset.mem_filter.mp hx
        have hxL := hTsub hxT
        have he := (hKJ x hxL).2.2
        rw [hJ3] at he
        have hk : 6 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 ^ 3 - 1 := by omega
          exact three_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have h2 : ∏ x ∈ U.filter (fun x => J x = 2), tailB x ≤
      ((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2) := by
    have h := shifted_fiber (u := 257 ^ 2) (s := 14) (by norm_num)
      (U.filter (fun x => J x = 2)) (fun x hx => by
        obtain ⟨hxU, hJ2⟩ := Finset.mem_filter.mp hx
        have hxL := hUsub hxU
        have he := (hKJ x hxL).2.2
        rw [hJ2] at he
        have hk : 14 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 ^ 2 - 1 := by omega
          apply hskip x hxL
          have hsub : ({528391, 2113567} : Finset ℕ) ⊆ fermatRoots := by
            decide +kernel
          apply hsub
          rw [hx']
          exact two_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have h1 : ∏ x ∈ U.filter (fun x => J x ≠ 2), tailB x ≤
      (538968064 / 538968062 : ℚ) := by
    have h := shifted_fiber (u := 257) (s := 21) (by decide)
      (U.filter (fun x => J x ≠ 2)) (fun x hx => by
        obtain ⟨hxU, hne2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxT, hne3⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hxL, hlt4⟩ := Finset.mem_filter.mp hxT
        have hJpos := (hKJ x hxL).2.1
        have hJ1 : J x = 1 := by omega
        have he := (hKJ x hxL).2.2
        rw [hJ1, pow_one] at he
        have hk : 21 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 - 1 := by omega
          apply hskip x hxL
          have hsub : ({4111, 16447, 263167, 16842751} : Finset ℕ) ⊆ fermatRoots := by
            decide +kernel
          apply hsub
          rw [hx']
          exact one_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have hU : ∏ x ∈ U, tailB x ≤
      (((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
        (538968064 / 538968062) := by
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun x => J x = 2)]
    exact mul_le_mul h2 h1
      (hn _ ((Finset.filter_subset _ _).trans hUsub)) (by norm_num)
  have hT : ∏ x ∈ T, tailB x ≤
      (((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
        ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
          (538968064 / 538968062)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => J x = 3)]
    exact mul_le_mul h3 hU (hn U hUsub) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 4 ≤ J x)]
  exact mul_le_mul h4 hT (hn T hTsub) (by norm_num)

/-- Bound every leaf outside the explicit thirteen-root set. -/
theorem remaining_tail_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hskip : ∀ x ∈ L, x ∉ allRoots) :
    ∏ x ∈ L, tailB x ≤ remainingTailConstant := by
  classical
  let M := L.filter (fun x => ¬ 257 ∣ x + 1)
  let Z := L.filter (fun x => 257 ∣ x + 1)
  have hMsub : M ⊆ L := Finset.filter_subset _ _
  have hZsub : Z ⊆ L := Finset.filter_subset _ _
  have hMform : ∀ x ∈ M, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hxL, hxn⟩ := Finset.mem_filter.mp hx
    exact two_pow_of_no_odd_prime (fun c hc h2 hd =>
      hxn (hleaf x hxL c hc h2 hd ▸ hd))
  have hM : ∏ x ∈ M, tailB x ≤ (2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4) := by
    apply mersenne_remainder_next (fun x hx => (hLp x (hMsub hx)).1) hMform
    intro x hx hxm
    have hsub : mersenneRoots ⊆ allRoots := by decide +kernel
    exact hskip x (hMsub hx) (hsub hxm)
  have hZ : ∏ x ∈ Z, tailB x ≤
      ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3)) *
        ((((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
          ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
            (538968064 / 538968062))) := by
    apply fermat_remainder_next (fun x hx => hLp x (hZsub hx))
      (fun x hx => hleaf x (hZsub hx))
      (fun x hx => (Finset.mem_filter.mp hx).2)
    intro x hx hxf
    have hsub : fermatRoots ⊆ allRoots := by decide +kernel
    exact hskip x (hZsub hx) (hsub hxf)
  have hZM := mul_le_mul hZ hM
    (Finset.prod_nonneg fun x hx => B_nonneg (hLp x (hMsub hx)).1.one_lt.le)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1)]
  refine hZM.trans_eq ?_
  norm_num [remainingTailConstant]

/-- The stronger tail keeps the original eight weights and treats five larger
exceptional roots with B. It assumes no unproved support or exponent bound. -/
theorem leaf_product_bound_next257 {L : Finset ℕ} (β : ℕ → ℚ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ tailB x)
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x) :
    ∏ x ∈ L, β x ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        tailConstant := by
  classical
  let T := L.filter (fun x => x ∉ baseRoots)
  have hTsub : T ⊆ L := Finset.filter_subset _ _
  have hExtra : ∀ x ∈ extraRoots, (1 : ℚ) ≤ tailB x := by
    simp only [extraRoots, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    norm_num [tailB]
  have hR : ∏ x ∈ T.filter (fun x => x ∉ extraRoots), tailB x ≤
      remainingTailConstant := by
    apply remaining_tail_next
      (fun x hx => hLp x (hTsub (Finset.mem_filter.mp hx).1))
      (fun x hx => hleaf x (hTsub (Finset.mem_filter.mp hx).1))
    intro x hx hall
    obtain ⟨hxT, hxE⟩ := Finset.mem_filter.mp hx
    have hxB := (Finset.mem_filter.mp hxT).2
    change x ∈ baseRoots ∪ extraRoots at hall
    exact (Finset.mem_union.mp hall).elim hxB hxE
  have hLarge := weighted_remove (L := T) (E := extraRoots) (β := tailB)
    (fun x hx => ⟨B_nonneg (hLp x (hTsub hx)).1.one_lt.le, le_rfl⟩) hExtra hR
  have hConstant : (∏ x ∈ extraRoots, tailB x) * remainingTailConstant =
      tailConstant := by
    norm_num [extraRoots, tailConstant, tailB]
  have hTail : ∏ x ∈ T, tailB x ≤ tailConstant := hLarge.trans_eq hConstant
  have hBase : ∀ x ∈ baseRoots, 1 ≤ β x := by
    simpa only [baseRoots] using h1
  have h := weighted_remove (L := L) (E := baseRoots) hβ hBase hTail
  have hProduct : (∏ x ∈ baseRoots, β x) =
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 := by
    norm_num [baseRoots]
    ring
  rw [hProduct] at h
  exact h


end OMA.Rob257Next607

#print axioms OMA.Rob257Next607.leaf_product_bound_next257

/- BEGIN COMPONENT: CloseNext.lean -/
/- Assemble DependenciesNext and TailsNext before this component. -/
namespace OMA.Rob257Next607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.Rob257Next607.AncestorHelpers

/-- Close the actual balance with the new complete leaf bound. -/
theorem close_next257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + 257 ^ 32) / (257 ^ 32)) *
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        tailConstant) < 2) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hβ0 : ∀ x ∈ L, 0 ≤ β x := by
    intro x hx
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (x : ℚ)).trans (hBd x (hLP hx)).1
  let W : ℚ :=
    β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 * tailConstant
  have hbound : ∏ x ∈ L, β x ≤ W :=
    leaf_product_bound_next257 β (fun x hx => hP x (hLP hx)) hleaf
      (fun x hx => ⟨hβ0 x hx, (hBd x (hLP hx)).2⟩) h1
  refine table_close
    (KK := (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)))
    (KKb := (((1 + 257 ^ 32 : ℕ) : ℚ) / ((257 ^ 32 : ℕ) : ℚ)))
    (C := (1 : ℚ)) (Z := ∏ x ∈ L, β x) (Zb := W) hm ?_
    (by positivity) (kk_le (z := 257) (a := 257) (e := e) (b := 32)
      (by decide) (le_refl 257) he) (by norm_num)
    (Finset.prod_nonneg fun x hx => hβ0 x hx) hbound ?_
  · simpa only [one_mul] using hmain
  · norm_num [W] at hnum ⊢
    exact hnum

end OMA.Rob257Next607

#print axioms OMA.Rob257Next607.close_next257

/- BEGIN COMPONENT: WeightsNext.lean -/
/-
The next3967-only607 support refinement. Assemble the actual proved
DependenciesNext, FiniteNext607, TailsNext and CloseNext before this component.
The path-product method is due to the ancestor contributors; the explicit
weights and finite successor certificates here have an independent rational audit.
-/
namespace OMA.Rob257Next607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.Rob257Next607.Shared
open OMA.Rob257Next607.AncestorHelpers

lemma low_next {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hcore : core ⊆ P) : ∀ p ∈ P, p ≤ 5056 → p ∈ core := by
  exact low_from_core hP E hcore (by decide) (by norm_num [core])

lemma bound223_next {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hlow : ∀ r ∈ P, r ≤ 5056 → r ∈ core) (hp : p ∈ P)
    (hd : 223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 223 ≤ r) :
    200001 ≤ p := by
  obtain ⟨hclosed, _, hsq⟩ := facts257 hP E
  have ha : ∀ r ∈ avoid223, ¬ r ∣ p + 1 := avoid_from_support (U := ∅)
    (fun r hr hr2 hr257 hdr => hclosed r hr hr2 hr257 p hp hdr)
    hlow hmin (by simp) avoid223_spec
  have hs := hsq 223 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 223) (K := 897) (S := avoid223) (U := {1783})
      (hP p hp).1 hd ha hs (fun t ht ha hs => table223 t ha hs ht) with h | h
  · have heq : p = 1783 := by simpa using h
    subst p
    have hf := hlow 1783 hp (by decide)
    norm_num [core] at hf
  · omega

lemma bound3967_next {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (h7933 : 7933 ∉ P) (hp : p ∈ P) (hd : 3967 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 3967 ≤ r) :
    126943 ≤ p := by
  have ha : ∀ r ∈ avoid3967, ¬ r ∣ p + 1 := min_avoids hmin avoid3967_spec
  have hs := (facts257 hP E).2.2 3967 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 3967) (K := 32) (S := avoid3967) (U := {7933})
      (hP p hp).1 hd ha hs (fun t ht ha hs => table3967 t ha hs ht) with h | h
  · have heq : p = 7933 := by simpa using h
    exact (h7933 (heq ▸ hp)).elim
  · exact h

lemma bound607_next {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hlow : ∀ r ∈ P, r ≤ 5056 → r ∈ core) (hp : p ∈ P)
    (hd : 607 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 607 ≤ r) :
    p = 19423 ∨ 38847 ≤ p := by
  have ha : ∀ r ∈ avoid607, ¬ r ∣ p + 1 := min_avoids hmin avoid607_spec
  have hs := (facts257 hP E).2.2 607 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 607) (K := 64) (S := avoid607) (U := {1213, 19423})
      (hP p hp).1 hd ha hs (fun t ht ha hs => table607 t ha hs ht) with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · have hf := hlow 1213 hp (by decide)
      norm_num [core] at hf
    · exact Or.inl rfl
  · exact Or.inr h

lemma bound19423_next {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hp : p ∈ P) (hd : 19423 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 19423 ≤ r) :
    155383 ≤ p := by
  have ha : ∀ r ∈ avoid19423, ¬ r ∣ p + 1 := min_avoids hmin avoid19423_spec
  have hs := (facts257 hP E).2.2 19423 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 19423) (K := 8) (S := avoid19423) (U := ∅)
      (hP p hp).1 hd ha hs (fun t ht ha hs => False.elim
        (Finset.notMem_empty _ (table19423 t ha hs ht))) with h | h
  · exact (Finset.notMem_empty p h).elim
  · exact h

def weight (p : ℕ) : ℚ :=
  if p = 3 then (4/3)*((6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382))))) else
  if p = 5 then (6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382)))) else
  if p = 7 then (8/7)*((224/223)*(200002/200000)) else
  if p = 19 then (20/19)*((608/607)*((19424/19423)*(155384/155382))) else
  if p = 31 then (32/31)*((3968/3967)*(126944/126942)) else
  if p = 127 then 1 else
  if p = 223 then (224/223)*(200002/200000) else
  if p = 607 then (608/607)*((19424/19423)*(155384/155382)) else
  if p = 3967 then (3968/3967)*(126944/126942) else
  if p = 4111 then 1 else
  if p = 8191 then 1 else
  if p = 16447 then (16448/16447)*(200002/200000) else
  if p = 19423 then (19424/19423)*(155384/155382) else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)

lemma weight_bounds {p : ℕ} (hp : 2 ≤ p)
    (h127 : p ≠ 127) (h4111 : p ≠ 4111) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h3 : p = 3
  · subst p
    norm_num [weight]
  by_cases h5 : p = 5
  · subst p
    norm_num [weight]
  by_cases h7 : p = 7
  · subst p
    norm_num [weight]
  by_cases h19 : p = 19
  · subst p
    norm_num [weight]
  by_cases h31 : p = 31
  · subst p
    norm_num [weight]
  by_cases h223 : p = 223
  · subst p
    norm_num [weight]
  by_cases h607 : p = 607
  · subst p
    norm_num [weight]
  by_cases h3967 : p = 3967
  · subst p
    norm_num [weight]
  by_cases h16447 : p = 16447
  · subst p
    norm_num [weight]
  by_cases h19423 : p = 19423
  · subst p
    norm_num [weight]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h19, if_neg h31, if_neg h127, if_neg h223, if_neg h607, if_neg h3967, if_neg h4111, if_neg h8191, if_neg h16447, if_neg h19423]
  exact ⟨one_add_le_B hp, le_rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem exclude_neither_next607 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e) (hcore : core ⊆ P)
    (h4111 : 4111 ∉ P) (h7933 : 7933 ∉ P) (h8191 : 8191 ∉ P) : False := by
  have hlow := low_next hP E hcore
  have h127 : 127 ∉ P := by
    intro hp
    have hf := hlow 127 hp (by decide)
    norm_num [core] at hf
  have h3 : 3 ∈ P := hcore (by norm_num [core])
  have h5 : 5 ∈ P := hcore (by norm_num [core])
  have h7 : 7 ∈ P := hcore (by norm_num [core])
  have h19 : 19 ∈ P := hcore (by norm_num [core])
  have h31 : 31 ∈ P := hcore (by norm_num [core])
  have h223 : 223 ∈ P := hcore (by norm_num [core])
  have h607 : 607 ∈ P := hcore (by norm_num [core])
  have h3967 : 3967 ∈ P := hcore (by norm_num [core])
  obtain ⟨_, huniq, hsq⟩ := facts257 hP E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p hp => weight_bounds (hP p hp).1.two_le
      (fun h => h127 (h ▸ hp)) (fun h => h4111 (h ▸ hp))
      (fun h => h8191 (h ▸ hp))
  apply close_next257 hP E hm he weight hBd
  · intro p hp c hc hd hmin hspec
    have hb := (hBd p hp).2
    have hmin' : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → c ≤ r :=
      fun r hr hr2 hr257 hdr => hmin r hr hr2 (by simpa using hr257) hdr
    by_cases hc3 : c = 3
    · subst c
      have howner : p = 5 := huniq 3 (by norm_num) (by decide) (by decide)
        p hp 5 h5 hd (by norm_num)
      subst p
      norm_num [weight]
    by_cases hc5 : c = 5
    · subst c
      have howner : p = 19 := huniq 5 (by norm_num) (by decide) (by decide)
        p hp 19 h19 hd (by norm_num)
      subst p
      norm_num [weight]
    by_cases hc7 : c = 7
    · subst c
      have howner : p = 223 := huniq 7 (by norm_num) (by decide) (by decide)
        p hp 223 h223 hd (by norm_num)
      subst p
      norm_num [weight]
    by_cases hc19 : c = 19
    · subst c
      have howner : p = 607 := huniq 19 (by norm_num) (by decide) (by decide)
        p hp 607 h607 hd (by norm_num)
      subst p
      norm_num [weight]
    by_cases hc31 : c = 31
    · subst c
      have howner : p = 3967 := huniq 31 (by norm_num) (by decide) (by decide)
        p hp 3967 h3967 hd (by norm_num)
      subst p
      norm_num [weight]
    by_cases hc223 : c = 223
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 200001) (bound223_next hP E hlow hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (223 : ℚ))).trans (by norm_num [weight])
    by_cases hc3967 : c = 3967
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 126943) (bound3967_next hP E h7933 hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (3967 : ℚ))).trans (by norm_num [weight])
    by_cases hc19423 : c = 19423
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 155383) (bound19423_next hP E hp hd hmin'))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (19423 : ℚ))).trans (by norm_num [weight])
    by_cases hc16447 : c = 16447
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ 200001) (successor16447_ge200001 (hP p hp).1 hd hmin' (hsq 16447 (by norm_num) (by decide) (by decide) p hp)))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / (16447 : ℚ))).trans (by norm_num [weight])
    by_cases hc607 : c = 607
    · subst c
      rcases bound607_next hP E hlow hp hd hmin' with rfl | hge
      · norm_num [weight]
      · have hfar := hb.trans (B_anti (by decide : 2 ≤ 38847) hge)
        exact (mul_le_mul_of_nonneg_left hfar
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (607 : ℚ))).trans (by norm_num [weight])
    by_cases hc127 : c = 127
    · exact (h127 (hc127 ▸ hc)).elim
    by_cases hc4111 : c = 4111
    · exact (h4111 (hc4111 ▸ hc)).elim
    by_cases hc8191 : c = 8191
    · exact (h8191 (hc8191 ▸ hc)).elim
    exact (hspec (by simp [weight, hc3, hc5, hc7, hc19, hc31, hc127, hc223, hc607, hc3967, hc4111, hc8191, hc16447, hc19423])).elim
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · norm_num [weight, tailConstant, remainingTailConstant, tailB]

/-- In the3967-only607 family, at least one of7933 and8191 occurs. -/
theorem force_7933_or_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e)
    (hbase : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P)
    (h3967 : 3967 ∈ P) (h4111 : 4111 ∉ P) : 7933 ∈ P ∨ 8191 ∈ P := by
  classical
  by_cases h7933 : 7933 ∈ P
  · exact Or.inl h7933
  by_cases h8191 : 8191 ∈ P
  · exact Or.inr h8191
  have hcore : core ⊆ P := by
    intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact h3967 | exact hbase (by decide)
  exact (exclude_neither_next607 hP E hm he hcore h4111 h7933 h8191).elim

/-- The same core forbids both7933 and8191 by its lower abundance. -/
theorem not_both_7933_and_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hbase : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P)
    (h3967 : 3967 ∈ P) : ¬ (7933 ∈ P ∧ 8191 ∈ P) := by
  rintro ⟨h7933, h8191⟩
  apply lower_kill hP (by norm_num : Nat.Prime 257) E
    (S := {3, 5, 7, 19, 31, 223, 607, 3967, 7933, 8191})
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact h7933 | exact h8191 | exact h3967 | exact hbase (by decide)
  · norm_num

/-- Exactly one of7933 and8191 belongs to the simple-prime support. -/
theorem exactly_one_7933_8191 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e)
    (hbase : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P)
    (h3967 : 3967 ∈ P) (h4111 : 4111 ∉ P) :
    (7933 ∈ P ∨ 8191 ∈ P) ∧ ¬ (7933 ∈ P ∧ 8191 ∈ P) := by
  exact ⟨force_7933_or_8191 hP E hm he hbase h3967 h4111,
    not_both_7933_and_8191 hP E hbase h3967⟩

end OMA.Rob257Next607

#print axioms OMA.Rob257Next607.exclude_neither_next607
#print axioms OMA.Rob257Next607.force_7933_or_8191
#print axioms OMA.Rob257Next607.not_both_7933_and_8191
#print axioms OMA.Rob257Next607.exactly_one_7933_8191
