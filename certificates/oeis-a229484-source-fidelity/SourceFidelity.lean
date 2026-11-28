import Mathlib

/-!
# Source fidelity for the OEIS A229484 infinitude statement

Sources: https://oeis.org/A229484 (revision 6, 2025-11-05; OEIS text CC BY-SA 4.0)
and Zhi-Hong Sun, Inequalities for binomial coefficients, arXiv:1310.0353v2,
Conjecture 2.1. Formalization: @RobVanProd, assisted by OpenAI Codex
(GPT-6 Astra Pro).

The OEIS title uses k < m/2; the source paper uses k <= m/2.
This certificate proves that their admissible-pair sets differ exactly by
(2,1), so the infinitude assertions are equivalent. It also checks the
cross-multiplied natural inequalities against rational division and proves
that both indices are positive, as required by the paper's domain.
It does not prove either infinitude assertion.
-/

namespace A229484SourceFidelity

def intervalCondition (m k : ℕ) : Prop :=
  2 ^ m < (m + 1) * Nat.choose m k ∧ m * Nat.choose m k ≤ 2 ^ m

def strictPairs : Set (ℕ × ℕ) :=
  {p | 2 * p.2 < p.1 ∧ intervalCondition p.1 p.2}

def paperPairs : Set (ℕ × ℕ) :=
  {p | 2 * p.2 ≤ p.1 ∧ intervalCondition p.1 p.2}

theorem intervalCondition_pos {m k : ℕ} (h : intervalCondition m k) :
    0 < m ∧ 0 < k := by
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    have hl := h.1
    rw [hk0, Nat.choose_zero_right, Nat.mul_one] at hl
    have hp : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  refine ⟨?_, hk⟩
  by_contra hm
  have hz : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hl := h.1
  rw [hz, Nat.mul_zero] at hl
  exact Nat.not_lt_zero _ hl

theorem central_boundary (k : ℕ) (h : intervalCondition (2 * k) k) : k = 1 := by
  have hpow : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have hu : 2 * k * Nat.centralBinom k ≤ 4 ^ k := by
    simpa only [intervalCondition, Nat.centralBinom, hpow] using h.2
  have hk : k < 4 := by
    by_contra! hbig
    have hl := Nat.four_pow_lt_mul_centralBinom k hbig
    have hmul : k * Nat.centralBinom k ≤ 2 * k * Nat.centralBinom k :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  interval_cases k <;> norm_num [intervalCondition, Nat.choose] at *

theorem paperPairs_eq_insert : paperPairs = insert (2, 1) strictPairs := by
  ext p
  rcases p with ⟨m, k⟩
  simp only [paperPairs, strictPairs, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hh, hi⟩
    by_cases hs : 2 * k < m
    · exact Or.inr ⟨hs, hi⟩
    · have hm : m = 2 * k := by omega
      subst m
      have hk := central_boundary k hi
      subst k
      exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hh, hi⟩)
    · norm_num [intervalCondition, Nat.choose]
    · exact ⟨hh.le, hi⟩

theorem infinitude_equivalent : strictPairs.Infinite ↔ paperPairs.Infinite := by
  rw [paperPairs_eq_insert]
  simp only [Set.Infinite, Set.finite_insert]

theorem intervalCondition_iff_rational (m k : ℕ) (hm : 0 < m) :
    intervalCondition m k ↔
      (2 : ℚ) ^ m / ((m : ℚ) + 1) < (Nat.choose m k : ℚ) ∧
        (Nat.choose m k : ℚ) ≤ (2 : ℚ) ^ m / (m : ℚ) := by
  have hm' : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hs : (0 : ℚ) < (m : ℚ) + 1 := by positivity
  rw [intervalCondition, div_lt_iff₀ hs, le_div_iff₀ hm']
  norm_cast
  simp [mul_comm]

theorem strict_half_iff_rational (m k : ℕ) :
    2 * k < m ↔ (k : ℚ) < (m : ℚ) / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
  norm_cast
  omega

theorem paper_half_iff_rational (m k : ℕ) :
    2 * k ≤ m ↔ (k : ℚ) ≤ (m : ℚ) / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
  norm_cast
  omega

theorem strictPairs_iff_rational (m k : ℕ) :
    (m, k) ∈ strictPairs ↔
      (k : ℚ) < (m : ℚ) / 2 ∧
      (2 : ℚ) ^ m / ((m : ℚ) + 1) < (Nat.choose m k : ℚ) ∧
      (Nat.choose m k : ℚ) ≤ (2 : ℚ) ^ m / (m : ℚ) := by
  constructor
  · rintro ⟨hh, hi⟩
    exact ⟨(strict_half_iff_rational m k).mp hh,
      (intervalCondition_iff_rational m k (by omega)).mp hi⟩
  · rintro ⟨hh, hi⟩
    have hh' := (strict_half_iff_rational m k).mpr hh
    exact ⟨hh', (intervalCondition_iff_rational m k (by omega)).mpr hi⟩

theorem paperPairs_iff_rational (m k : ℕ) :
    (m, k) ∈ paperPairs ↔
      0 < m ∧ 0 < k ∧ (k : ℚ) ≤ (m : ℚ) / 2 ∧
      (2 : ℚ) ^ m / ((m : ℚ) + 1) < (Nat.choose m k : ℚ) ∧
      (Nat.choose m k : ℚ) ≤ (2 : ℚ) ^ m / (m : ℚ) := by
  constructor
  · rintro ⟨hh, hi⟩
    obtain ⟨hm, hk⟩ := intervalCondition_pos hi
    exact ⟨hm, hk, (paper_half_iff_rational m k).mp hh,
      (intervalCondition_iff_rational m k hm).mp hi⟩
  · rintro ⟨hm, _, hh, hi⟩
    exact ⟨(paper_half_iff_rational m k).mpr hh,
      (intervalCondition_iff_rational m k hm).mpr hi⟩

theorem infinitude_iff_exact_statement : strictPairs.Infinite ↔
    Set.Infinite {p : ℕ × ℕ |
      2 * p.2 < p.1 ∧
      2 ^ p.1 < (p.1 + 1) * Nat.choose p.1 p.2 ∧
      p.1 * Nat.choose p.1 p.2 ≤ 2 ^ p.1} := Iff.rfl

end A229484SourceFidelity

#print axioms A229484SourceFidelity.intervalCondition_pos
#print axioms A229484SourceFidelity.central_boundary
#print axioms A229484SourceFidelity.paperPairs_eq_insert
#print axioms A229484SourceFidelity.infinitude_equivalent
#print axioms A229484SourceFidelity.strictPairs_iff_rational
#print axioms A229484SourceFidelity.paperPairs_iff_rational
#print axioms A229484SourceFidelity.infinitude_iff_exact_statement
