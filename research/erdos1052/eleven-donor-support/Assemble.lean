import Mathlib

/-!
Structural assembly of the registered exponent-eleven forest conclusion.
The seventeen numerical cases remain explicit hypotheses. Their finite data
come from the independently replayed certificates in numeric/certificates.
Only the completed certificate theorems may instantiate these hypotheses.
-/

namespace E11Forest

open scoped BigOperators

set_option maxRecDepth 4000 in
/-- The six prime suppliers of five below the cutoff. -/
theorem five_donor_below_127 {q : ℕ} (hq : q.Prime) (h5 : 5 ∣ q + 1)
    (hlt : q < 127) : q ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ) := by
  have hcheck : ∀ p ∈ Finset.range 127, p.Prime → 5 ∣ p + 1 →
      p ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ) := by decide
  exact hcheck q (Finset.mem_range.mpr hlt) hq h5

/-- The exact registered finite-forest statement follows from the seventeen
checked numerical exclusions, without any equality-balance assumption. -/
theorem finish_from_cases
    (h_no5 : NumericalCase [2, 3, 5, 7, 17, 67, 83, 331, 661]
      [] [])
    (h_no_donor : NumericalCase [2, 3, 7, 17, 67, 83, 331, 661]
      [5] [5])
    (h_donor_ge127 : NumericalCase [2, 3, 7, 17, 19, 29, 59, 67, 79, 83, 89, 109, 331, 661]
      [5] [])
    (h_donor_59 : NumericalCase [2, 3, 7, 17, 67, 83, 331, 661]
      [5, 59] [])
    (h_donor_79 : NumericalCase [2, 3, 7, 17, 67, 83, 331, 661]
      [5, 79] [])
    (h_donor_89 : NumericalCase [2, 3, 7, 17, 67, 83, 331, 661]
      [5, 89] [])
    (h_donor_109 : NumericalCase [2, 3, 7, 17, 67, 83, 331, 661]
      [5, 11, 109] [])
    (h_donor29_missing_11 : NumericalCase [2, 3, 7, 11, 17, 67, 83, 331, 661]
      [5, 29] [])
    (h_donor29_missing_23 : NumericalCase [2, 3, 7, 17, 23, 67, 83, 331, 661]
      [5, 29] [])
    (h_donor29_missing_31 : NumericalCase [2, 3, 7, 17, 31, 67, 83, 331, 661]
      [5, 29] [])
    (h_donor29_missing_43 : NumericalCase [2, 3, 7, 17, 43, 67, 83, 331, 661]
      [5, 29] [])
    (h_donor29_missing_47 : NumericalCase [2, 3, 7, 17, 47, 67, 83, 331, 661]
      [5, 29] [])
    (h_donor29_missing_61 : NumericalCase [2, 3, 7, 17, 61, 67, 83, 331, 661]
      [5, 29] [])
    (h_seeded_missing_71 : NumericalCase [2, 3, 7, 17, 67, 71, 83, 331, 661]
      [5, 11, 23, 29, 31, 43, 47, 61] [])
    (h_seeded_missing_127 : NumericalCase [2, 3, 7, 17, 67, 83, 127, 331, 661]
      [5, 11, 23, 29, 31, 43, 47, 61, 71] [])
    (h_seeded_missing_283 : NumericalCase [2, 3, 7, 17, 67, 83, 283, 331, 661]
      [5, 11, 23, 29, 31, 43, 47, 61, 71, 127] [])
    (h_seeded_missing_367 : NumericalCase [2, 3, 7, 17, 67, 83, 331, 367, 661]
      [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283] [])
    : ∀ (b : ℕ) (R : Finset ℕ),
      (∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
        p ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
      (∏ p ∈ R, (p + 1)) ∣ 2 ^ b * 2187 * (∏ p ∈ R, p) →
      1601 * (∏ p ∈ R, p) ≤ 1000 * (∏ p ∈ R, (p + 1)) →
      19 ∈ R ∨ ({5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283, 367} : Finset ℕ) ⊆ R := by
  intro b R hR hdiv hlower
  classical
  by_cases h19 : 19 ∈ R
  · exact Or.inl h19
  right
  have hbasic : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p hp => ⟨(hR p hp).1, (hR p hp).2.1, (hR p hp).2.2.1⟩
  have h2 : 2 ∉ R := fun hp => (hR 2 hp).2.1 rfl
  have h3 : 3 ∉ R := fun hp => (hR 3 hp).2.2.1 rfl
  have h7 : 7 ∉ R := fun hp => (hR 7 hp).2.2.2 (by decide)
  have h17 : 17 ∉ R := fun hp => (hR 17 hp).2.2.2 (by decide)
  have h67 : 67 ∉ R := fun hp => (hR 67 hp).2.2.2 (by decide)
  have h83 : 83 ∉ R := fun hp => (hR 83 hp).2.2.2 (by decide)
  have h331 : 331 ∉ R := fun hp => (hR 331 hp).2.2.2 (by decide)
  have h661 : 661 ∉ R := fun hp => (hR 661 hp).2.2.2 (by decide)
  have h5 : 5 ∈ R := by
    by_contra hn
    exact h_no5 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
      (by simp)
  obtain ⟨q, hq, hq5⟩ : ∃ q ∈ R, 5 ∣ q + 1 := by
    by_contra hn
    apply h_no_donor b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl; assumption)
    intro p hp r hr hd
    have hr5 : r = 5 := by simpa using hr
    subst r
    exact hn ⟨p, hp, hd⟩
  have hqlt : q < 127 := by
    by_contra hlt
    have hge : 127 ≤ q := by omega
    have hsmall : ∀ r : ℕ, r < 127 → 5 ∣ r + 1 → r ∉ R := by
      intro r hr hd hrR
      have heq := supplier_unique R b hbasic hdiv h5 hq hrR hq5 hd
      omega
    have h29abs : 29 ∉ R := hsmall 29 (by decide) (by decide)
    have h59abs : 59 ∉ R := hsmall 59 (by decide) (by decide)
    have h79abs : 79 ∉ R := hsmall 79 (by decide) (by decide)
    have h89abs : 89 ∉ R := hsmall 89 (by decide) (by decide)
    have h109abs : 109 ∉ R := hsmall 109 (by decide) (by decide)
    exact h_donor_ge127 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl; assumption)
      (by simp)
  have h29 : 29 ∈ R := by
    have hm := five_donor_below_127 (hbasic q hq).1 hq5 hqlt
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (h19 hq)
    · exact hq
    · exact False.elim (h_donor_59 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm : p ∈ ([5, 59] : List ℕ) := List.mem_toFinset.mp hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · exact False.elim (h_donor_79 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm : p ∈ ([5, 79] : List ℕ) := List.mem_toFinset.mp hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · exact False.elim (h_donor_89 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm : p ∈ ([5, 89] : List ℕ) := List.mem_toFinset.mp hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · have h11 : 11 ∈ R := supplier_closed R b (fun p hp => (hbasic p hp).1)
        hdiv hq (by decide) (by decide) (by decide) (by decide)
      exact False.elim (h_donor_109 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm : p ∈ ([5, 11, 109] : List ℕ) := List.mem_toFinset.mp hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl <;> assumption)
        (by simp))
  have h11 : 11 ∈ R := by
    by_contra hn
    exact h_donor29_missing_11 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h23 : 23 ∈ R := by
    by_contra hn
    exact h_donor29_missing_23 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h31 : 31 ∈ R := by
    by_contra hn
    exact h_donor29_missing_31 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h43 : 43 ∈ R := by
    by_contra hn
    exact h_donor29_missing_43 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h47 : 47 ∈ R := by
    by_contra hn
    exact h_donor29_missing_47 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h61 : 61 ∈ R := by
    by_contra hn
    exact h_donor29_missing_61 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 29] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h71 : 71 ∈ R := by
    by_contra hn
    exact h_seeded_missing_71 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 11, 23, 29, 31, 43, 47, 61] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h127 : 127 ∈ R := by
    by_contra hn
    exact h_seeded_missing_127 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h283 : 283 ∈ R := by
    by_contra hn
    exact h_seeded_missing_283 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h367 : 367 ∈ R := by
    by_contra hn
    exact h_seeded_missing_367 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm : p ∈ ([5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283] : List ℕ) := List.mem_toFinset.mp hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

end E11Forest
