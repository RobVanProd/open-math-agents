import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

namespace Erdos142Adjunction

/-- The two extrapolations of a pair cannot both lie in a four-term-free set.
This is the pair-completion observation in desk note 264089. -/
theorem no_two_extrapolations {A : Finset ℕ} {u v l r : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hl : l ∈ A) (hr : r ∈ A)
    (hleft : l + v = 2 * u) (hright : 2 * v = u + r) : False := by
  have hlu : l < u := by omega
  have hvr : v < r := by omega
  have hcard : ENat.card ({l, u, v, r} : Set ℕ) = 4 := by
    simp [show l ≠ u by omega, show l ≠ v by omega, show l ≠ r by omega,
      show u ≠ v by omega, show u ≠ r by omega, show v ≠ r by omega]
  have hap : ({l, u, v, r} : Set ℕ).IsAPOfLength 4 := by
    refine ⟨l, u - l, hcard, ?_⟩
    ext x
    constructor
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, by simp⟩
      · refine ⟨1, by norm_num, ?_⟩
        simp only [one_nsmul]
        omega
      · refine ⟨2, by norm_num, ?_⟩
        simp only [nsmul_eq_mul]
        omega
      · refine ⟨3, by norm_num, ?_⟩
        simp only [nsmul_eq_mul]
        omega
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      interval_cases i <;> simp only [nsmul_eq_mul, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> omega
  have hbad := hfree {l, u, v, r} (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hl
    · exact hu
    · exact hv
    · exact hr) hap
  norm_num at hbad

/-- A pair in a four-term-free set has at most two third-point completions
to a nontrivial three-term progression. The equations encode midpoint,
left extrapolation, and right extrapolation without truncated subtraction. -/
theorem pair_completion_card_le_two {A : Finset ℕ} {u v : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    (A.filter (fun z => z ≠ u ∧ z ≠ v ∧
      (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z))).card ≤ 2 := by
  classical
  by_cases hleft : ∃ l ∈ A, l + v = 2 * u
  · obtain ⟨l, hl, heq⟩ := hleft
    have hsub : A.filter (fun z => z ≠ u ∧ z ≠ v ∧
        (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z)) ⊆
        {(u + v) / 2, l} := by
      intro z hz
      obtain ⟨hzA, _, _, hmid | hlow | hhigh⟩ := Finset.mem_filter.mp hz
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        omega
      · exact (no_two_extrapolations hfree hu hv huv hl hzA heq hhigh).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : A.filter (fun z => z ≠ u ∧ z ≠ v ∧
        (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z)) ⊆
        {(u + v) / 2, 2 * v - u} := by
      intro z hz
      obtain ⟨hzA, _, _, hmid | hlow | hhigh⟩ := Finset.mem_filter.mp hz
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        omega
      · exact (hleft ⟨z, hzA, hlow⟩).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Erdos142Adjunction
