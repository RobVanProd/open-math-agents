import Mathlib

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
