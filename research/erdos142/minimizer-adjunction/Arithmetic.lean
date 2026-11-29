import Mathlib

/-!
Arithmetic for the finite minimizer adjunction argument on Erdos 142.

The ordinary argument is due to thematthewdunlop-cpu, desk note 264089.
These lemmas formalize its insertion and final assembly calculations over Nat.
They do not prove the registered H2 or its missing independent-set bound.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

/-- Adding a vertex to a positive-size minimizer forces this strict degree bound. -/
theorem insertion_degree_bound (s e d : ℕ) (hs : 0 < s)
    (hmin : (s + e) * (s + 1) ^ 3 ≤ (s + 1 + e + d) * s ^ 3) :
    2 * s + 3 * e < s * d := by
  have hrest : 0 < 3 * s ^ 2 + 3 * s * e + s + e := by positivity
  have hexpanded :
      (s + 1 + e) * s ^ 3 +
          (s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e)) ≤
        (s + 1 + e) * s ^ 3 + s ^ 3 * d := by
    calc
      _ = (s + e) * (s + 1) ^ 3 := by ring
      _ ≤ (s + 1 + e + d) * s ^ 3 := hmin
      _ = _ := by ring
  have hreduced :
      s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e) ≤
        s ^ 3 * d := Nat.le_of_add_le_add_left hexpanded
  have hscaled : s ^ 2 * (2 * s + 3 * e) < s ^ 2 * (s * d) := by
    calc
      _ < s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e) :=
        Nat.lt_add_of_pos_right hrest
      _ ≤ s ^ 3 * d := hreduced
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Convert the pair-completion budget into the cubic bound used by the sum. -/
theorem pair_budget_capacity (s e D : ℕ) (hs : 0 < s)
    (hbudget : 3 * e + D ≤ s * (s - 1)) :
    s * (2 * s + 3 * e + D) ≤ s ^ 3 + s ^ 2 := by
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
  have hmul : s * (s - 1) + s = s * s := by
    calc
      _ = s * (s - 1 + 1) := by ring
      _ = _ := by rw [hs1]
  have hlinear : 2 * s + 3 * e + D ≤ s * s + s := by omega
  calc
    _ ≤ s * (s * s + s) := Nat.mul_le_mul_left s hlinear
    _ = _ := by ring

/-- Split the desired total into the contribution on S and on its complement. -/
theorem adjunction_total_identity (a s e : ℕ) (hsa : s ≤ a) :
    3 * a * e + 2 * a * s =
      s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) := by
  have ha : s + (a - s) = a := by omega
  calc
    _ = a * (2 * s + 3 * e) := by ring
    _ = (s + (a - s)) * (2 * s + 3 * e) := by rw [ha]
    _ = _ := by ring

/-- Weak final bound, including the empty-complement case a = s. -/
theorem adjunction_bound (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) ≤ s * D) :
    3 * a * e + 2 * a * s ≤ s ^ 3 + s ^ 2 := by
  calc
    _ = s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) :=
      adjunction_total_identity a s e hsa
    _ ≤ s * (2 * s + 3 * e) + s * D :=
      Nat.add_le_add_left haggregate _
    _ = s * (2 * s + 3 * e + D) := by ring
    _ ≤ s ^ 3 + s ^ 2 := pair_budget_capacity s e D hs hbudget

/-- Strict aggregate input propagates to a strict final bound. -/
theorem adjunction_strict_bound (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) < s * D) :
    3 * a * e + 2 * a * s < s ^ 3 + s ^ 2 := by
  calc
    _ = s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) :=
      adjunction_total_identity a s e hsa
    _ < s * (2 * s + 3 * e) + s * D :=
      Nat.add_lt_add_left haggregate _
    _ = s * (2 * s + 3 * e + D) := by ring
    _ ≤ s ^ 3 + s ^ 2 := pair_budget_capacity s e D hs hbudget

/-- Package the weak conclusion and strictness for a proper ambient extension. -/
theorem adjunction_bound_and_strict (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) ≤ s * D)
    (hstrict : s < a → (a - s) * (2 * s + 3 * e) < s * D) :
    (3 * a * e + 2 * a * s ≤ s ^ 3 + s ^ 2) ∧
      (s < a → 3 * a * e + 2 * a * s < s ^ 3 + s ^ 2) := by
  exact ⟨adjunction_bound a s e D hs hsa hbudget haggregate,
    fun hsa' => adjunction_strict_bound a s e D hs hsa hbudget (hstrict hsa')⟩

end Erdos142Adjunction
