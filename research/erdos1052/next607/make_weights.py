from pathlib import Path

common='''    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
'''
s='''import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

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
'''+common+'''    (hcore : core ⊆ P) : ∀ p ∈ P, p ≤ 5056 → p ∈ core := by
  exact low_from_core hP E hcore (by decide) (by norm_num [core])

lemma bound223_next {m e p : ℕ} {P : Finset ℕ}
'''+common+'''    (hlow : ∀ r ∈ P, r ≤ 5056 → r ∈ core) (hp : p ∈ P)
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
'''+common+'''    (h7933 : 7933 ∉ P) (hp : p ∈ P) (hd : 3967 ∣ p + 1)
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
'''+common+'''    (hlow : ∀ r ∈ P, r ≤ 5056 → r ∈ core) (hp : p ∈ P)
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
'''+common+'''    (hp : p ∈ P) (hd : 19423 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ p + 1 → 19423 ≤ r) :
    155383 ≤ p := by
  have ha : ∀ r ∈ avoid19423, ¬ r ∣ p + 1 := min_avoids hmin avoid19423_spec
  have hs := (facts257 hP E).2.2 19423 (by norm_num) (by decide) (by decide) p hp
  rcases successor_cases (c := 19423) (K := 8) (S := avoid19423) (U := ∅)
      (hP p hp).1 hd ha hs (fun t ht ha hs => False.elim
        (Finset.notMem_empty _ (table19423 t ha hs ht))) with h | h
  · exact (Finset.notMem_empty p h).elim
  · exact h

'''
weights={
3:'(4/3)*((6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382)))))',
5:'(6/5)*((20/19)*((608/607)*((19424/19423)*(155384/155382))))',
7:'(8/7)*((224/223)*(200002/200000))',
19:'(20/19)*((608/607)*((19424/19423)*(155384/155382)))',
31:'(32/31)*((3968/3967)*(126944/126942))',
127:'1',
223:'(224/223)*(200002/200000)',
607:'(608/607)*((19424/19423)*(155384/155382))',
3967:'(3968/3967)*(126944/126942)',
4111:'1',
8191:'1',
16447:'(16448/16447)*(200002/200000)',
19423:'(19424/19423)*(155384/155382)',
}
s+='def weight (p : ℕ) : ℚ :=\n'+''.join(f'  if p = {p} then {v} else\n' for p,v in weights.items())+'  ((p : ℚ) + 1) / ((p : ℚ) - 1)\n\n'
s+='''lemma weight_bounds {p : ℕ} (hp : 2 ≤ p)
    (h127 : p ≠ 127) (h4111 : p ≠ 4111) (h8191 : p ≠ 8191) :
    1 + 1 / (p : ℚ) ≤ weight p ∧
      weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
'''
for c in weights:
 if c in (127,4111,8191):continue
 s+=f'''  by_cases h{c} : p = {c}
  · subst p
    norm_num [weight]
'''
s+='  simp only [weight, '+', '.join('if_neg h'+str(c) for c in weights)+']\n  exact ⟨one_add_le_B hp, le_rfl⟩\n\n'
s+='''set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem exclude_neither_next607 {m e : ℕ} {P : Finset ℕ}
'''+common+'''    (hm : 24 ≤ m) (he : 32 ≤ e) (hcore : core ⊆ P)
    (h4111 : 4111 ∉ P) (h7933 : 7933 ∉ P) (h8191 : 8191 ∉ P) : False := by
  have hlow := low_next hP E hcore
  have h127 : 127 ∉ P := by
    intro hp
    have hf := hlow 127 hp (by decide)
    norm_num [core] at hf
'''
for c in [3,5,7,19,31,223,607,3967]:s+=f'  have h{c} : {c} ∈ P := hcore (by norm_num [core])\n'
s+='''  obtain ⟨_, huniq, hsq⟩ := facts257 hP E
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
'''
for c,owner in [(3,5),(5,19),(7,223),(19,607),(31,3967)]:
 s+=f'''    by_cases hc{c} : c = {c}
    · subst c
      have howner : p = {owner} := huniq {c} (by norm_num) (by decide) (by decide)
        p hp {owner} h{owner} hd (by norm_num)
      subst p
      norm_num [weight]
'''
for c,bound,proof in [(223,200001,"bound223_next hP E hlow hp hd hmin'"),(3967,126943,"bound3967_next hP E h7933 hp hd hmin'"),(19423,155383,"bound19423_next hP E hp hd hmin'"),(16447,200001,"successor16447_ge200001 (hP p hp).1 hd hmin' (hsq 16447 (by norm_num) (by decide) (by decide) p hp)")]:
 s+=f'''    by_cases hc{c} : c = {c}
    · subst c
      have hfar := hb.trans (B_anti (by decide : 2 ≤ {bound}) ({proof}))
      exact (mul_le_mul_of_nonneg_left hfar
        (by positivity : (0 : ℚ) ≤ 1 + 1 / ({c} : ℚ))).trans (by norm_num [weight])
'''
s+='''    by_cases hc607 : c = 607
    · subst c
      rcases bound607_next hP E hlow hp hd hmin' with rfl | hge
      · norm_num [weight]
      · have hfar := hb.trans (B_anti (by decide : 2 ≤ 38847) hge)
        exact (mul_le_mul_of_nonneg_left hfar
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (607 : ℚ))).trans (by norm_num [weight])
'''
for c in [127,4111,8191]:
 s+=f'''    by_cases hc{c} : c = {c}
    · exact (h{c} (hc{c} ▸ hc)).elim
'''
s+='    exact (hspec (by simp [weight, '+', '.join('hc'+str(c) for c in weights)+'])).elim\n'
s+='''  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
  · norm_num [weight, tailConstant, remainingTailConstant, tailB]

/-- In the3967-only607 family, at least one of7933 and8191 occurs. -/
theorem force_7933_or_8191 {m e : ℕ} {P : Finset ℕ}
'''+common+'''    (hm : 24 ≤ m) (he : 32 ≤ e)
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
'''+common+'''    (hbase : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P)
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
'''+common+'''    (hm : 24 ≤ m) (he : 32 ≤ e)
    (hbase : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P)
    (h3967 : 3967 ∈ P) (h4111 : 4111 ∉ P) :
    (7933 ∈ P ∨ 8191 ∈ P) ∧ ¬ (7933 ∈ P ∧ 8191 ∈ P) := by
  exact ⟨force_7933_or_8191 hP E hm he hbase h3967 h4111,
    not_both_7933_and_8191 hP E hbase h3967⟩

end OMA.Rob257Next607
'''
Path('round9/next607/WeightsNext.lean').write_text(s)
print('weight lines',len(s.splitlines()))
