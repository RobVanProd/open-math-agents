import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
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
