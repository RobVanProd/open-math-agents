import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Three deleted points at the boundary N = 3*k - 2

This characterizes all three-point complements that avoid nonconstant
k-term arithmetic progressions, using the canonical FC AP-free definition.
It is a finite structural helper, with no assertion of an asymptotic result
or of mathematical priority.

The eight initial general helpers are copied unchanged from our checked
SecondBand.lean certificate. The first three originate in @mucoucah's R3
reduction at lefttosolve2/open-math-agents commit
34b452fada8ed7cfc76cde31d4e97527a191e454; the remaining general erasure helpers
originate in our earlier critical-interval certificate, published at
RobVanProd/open-math-agents commit 24d822e862d1f637ca5f497c78b6a8d02f04d492.

Kernel-checked with Lean 4.33.1, formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. Both audited declarations
use only propext, Classical.choice, and Quot.sound.
-/

namespace Erdos142ThirdBoundary

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU


/-- A free set omits a term from each specified nonconstant progression. -/
lemma missing_term {S : Finset ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (a d : ℕ) (hd : 0 < d) :
    ∃ i < k, a + i * d ∉ S := by
  have hno := (apFree_iff (show 1 < k by omega)).mp hfree
  by_contra! hall
  exact hno ⟨a, d, hd, hall⟩

lemma card_le_of_missing {S U : Finset ℕ} {x : ℕ}
    (hsub : S ⊆ U) (hxU : x ∈ U) (hxS : x ∉ S) :
    S.card ≤ U.card - 1 := by
  have hsub' : S ⊆ U.erase x := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, hsub ha⟩
    intro hax
    subst a
    exact hxS ha
  have hcard := Finset.card_le_card hsub'
  rw [Finset.card_erase_of_mem hxU] at hcard
  exact hcard

lemma card_le_of_two_missing {S U : Finset ℕ} {x y : ℕ}
    (hsub : S ⊆ U) (hxU : x ∈ U) (hyU : y ∈ U)
    (hxy : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) :
    S.card ≤ U.card - 2 := by
  have hsub' : S ⊆ U.erase x := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨?_, hsub ha⟩
    intro hax
    subst a
    exact hxS ha
  have hyU' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  have hcard := card_le_of_missing hsub' hyU' hyS
  rw [Finset.card_erase_of_mem hxU] at hcard
  omega

/-- A point of the ambient set missing from a double erasure is one of the
specified deleted points. -/
lemma deleted_point {U : Finset ℕ} {x y z : ℕ} (hzU : z ∈ U)
    (hz : z ∉ (U.erase x).erase y) : z = x ∨ z = y := by
  by_contra! h
  exact hz (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hzU⟩⟩)

lemma pair_erase_card {U : Finset ℕ} {x y : ℕ}
    (hxU : x ∈ U) (hyU : y ∈ U) (hxy : x ≠ y) :
    ((U.erase x).erase y).card = U.card - 2 := by
  have hyU' : y ∈ U.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyU⟩
  rw [Finset.card_erase_of_mem hyU', Finset.card_erase_of_mem hxU]
  omega

/-- The only possible steps at the third boundary, with their exact start ranges. -/
lemma boundary_step {k a d : ℕ} (hk : 3 ≤ k) (ha : 1 ≤ a) (hd : 0 < d)
    (hlast : a + (k - 1) * d ≤ 3 * k - 2) :
    (d = 1 ∧ a ≤ 2 * k - 1) ∨ (d = 2 ∧ a ≤ k) ∨ (d = 3 ∧ a = 1) := by
  have hkpred : k - 1 + 1 = k := by omega
  have hN : 3 * k - 2 + 2 = 3 * k := by omega
  have hdle : d ≤ 3 := by
    by_contra! hlarge
    have hmul := Nat.mul_le_mul_left (k - 1) (show 4 ≤ d by omega)
    nlinarith
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · left; exact ⟨rfl, by omega⟩
  · right; left; exact ⟨rfl, by omega⟩
  · right; right; exact ⟨rfl, by omega⟩

/-- A missing ambient point of a triple erasure is one of its three holes. -/
lemma deleted_point_three {U : Finset ℕ} {x y z w : ℕ} (hwU : w ∈ U)
    (hw : w ∉ ((U.erase x).erase y).erase z) : w = x ∨ w = y ∨ w = z := by
  by_contra! h
  exact hw (Finset.mem_erase.mpr ⟨h.2.2,
    Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_erase.mpr ⟨h.1, hwU⟩⟩⟩)

/-- Step-one gaps, the three possible parity patterns, and the unique step-three AP. -/
def ThreeHoleConditions (k x y z : ℕ) : Prop :=
  (x ≤ k ∧ y - x ≤ k ∧ z - y ≤ k ∧ 2 * k - 1 ≤ z) ∧
  ((x % 2 = y % 2 ∧ y % 2 ≠ z % 2 ∧ z ≤ 2 * k) ∨
    (y % 2 = z % 2 ∧ x % 2 ≠ y % 2 ∧ k - 1 ≤ x) ∨
    (x % 2 = z % 2 ∧ x % 2 ≠ y % 2)) ∧
  (x % 3 = 1 ∨ y % 3 = 1 ∨ z % 3 = 1)

set_option maxHeartbeats 1000000 in
/-- Exact three-hole criterion at N = 3*k-2. -/
theorem triple_erase_free_iff {k x y z : ℕ} (hk : 3 ≤ k)
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 3 * k - 2) :
    ((((((Finset.Icc 1 (3 * k - 2)).erase x).erase y).erase z : Finset ℕ) :
      Set ℕ).IsAPOfLengthFree k) ↔ ThreeHoleConditions k x y z := by
  constructor
  · intro hfree
    have hfirst : x ≤ k := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree 1 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h <;> omega
    have hlast : 2 * k - 1 ≤ z := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree (2 * k - 1) 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 2 * k - 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h <;> omega
    have hgapxy : y - x ≤ k := by
      by_contra! hlarge
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree (x + 1) 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : x + 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h <;> omega
    have hgapyz : z - y ≤ k := by
      by_contra! hlarge
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree (y + 1) 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : y + 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h <;> omega
    have htwo (a : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
        (a ≤ x ∧ x < a + 2 * k ∧ x % 2 = a % 2) ∨
        (a ≤ y ∧ y < a + 2 * k ∧ y % 2 = a % 2) ∨
        (a ≤ z ∧ z < a + 2 * k ∧ z % 2 = a % 2) := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree a 2 (by omega)
      have hiU : a + i * 2 ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h
      · left; omega
      · right; left; omega
      · right; right; omega
    have hstart₁ := htwo 1 (by omega) (by omega)
    have hstart₂ := htwo 2 (by omega) (by omega)
    have hend₁ := htwo (k - 1) (by omega) (by omega)
    have hend₂ := htwo k (by omega) (by omega)
    have hparity :
        (x % 2 = y % 2 ∧ y % 2 ≠ z % 2 ∧ z ≤ 2 * k) ∨
        (y % 2 = z % 2 ∧ x % 2 ≠ y % 2 ∧ k - 1 ≤ x) ∨
        (x % 2 = z % 2 ∧ x % 2 ≠ y % 2) := by
      by_cases hxypar : x % 2 = y % 2
      · left
        have hyzpar : y % 2 ≠ z % 2 := by
          rcases hstart₁ with h₁ | h₁ | h₁ <;>
            rcases hstart₂ with h₂ | h₂ | h₂ <;> omega
        refine ⟨hxypar, hyzpar, ?_⟩
        rcases hstart₁ with h₁ | h₁ | h₁ <;>
          rcases hstart₂ with h₂ | h₂ | h₂ <;> omega
      · by_cases hyzpar : y % 2 = z % 2
        · right; left
          refine ⟨hyzpar, hxypar, ?_⟩
          rcases hend₁ with h₁ | h₁ | h₁ <;>
            rcases hend₂ with h₂ | h₂ | h₂ <;> omega
        · right; right
          exact ⟨by omega, hxypar⟩
    have hthree : x % 3 = 1 ∨ y % 3 = 1 ∨ z % 3 = 1 := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree 1 3 (by omega)
      have hiU : 1 + i * 3 ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point_three hiU hmiss with h | h | h
      · left; omega
      · right; left; omega
      · right; right; omega
    exact ⟨⟨hfirst, hgapxy, hgapyz, hlast⟩, hparity, hthree⟩
  · rintro ⟨⟨hfirst, hgapxy, hgapyz, hlastHole⟩, hparity, hthree⟩
    apply (apFree_iff (show 1 < k by omega)).mpr
    rintro ⟨a, d, hd, hall⟩
    have hallU (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 (3 * k - 2) :=
      Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hall i hi)))
    have ha : 1 ≤ a := by
      simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
    have hlast : a + (k - 1) * d ≤ 3 * k - 2 :=
      (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
    have havoid (i : ℕ) (hi : i < k) :
        a + i * d ≠ x ∧ a + i * d ≠ y ∧ a + i * d ≠ z := by
      have hm := hall i hi
      simp only [Finset.mem_coe, Finset.mem_erase] at hm
      exact ⟨hm.2.2.1, hm.2.1, hm.1⟩
    rcases boundary_step hk ha hd hlast with ⟨rfl, hab⟩ | ⟨rfl, hab⟩ | ⟨rfl, rfl⟩
    · have hhit : (a ≤ x ∧ x < a + k) ∨
          (a ≤ y ∧ y < a + k) ∨ (a ≤ z ∧ z < a + k) := by omega
      rcases hhit with h | h | h
      · exact (havoid (x - a) (by omega)).1 (by omega)
      · exact (havoid (y - a) (by omega)).2.1 (by omega)
      · exact (havoid (z - a) (by omega)).2.2 (by omega)
    · have hhit :
          (a ≤ x ∧ x < a + 2 * k ∧ x % 2 = a % 2) ∨
          (a ≤ y ∧ y < a + 2 * k ∧ y % 2 = a % 2) ∨
          (a ≤ z ∧ z < a + 2 * k ∧ z % 2 = a % 2) := by
        rcases hparity with ⟨hxypar, hyzpar, hzupper⟩ |
          ⟨hyzpar, hxypar, hxlower⟩ | ⟨hxzpar, hxypar⟩ <;> omega
      rcases hhit with h | h | h
      · exact (havoid ((x - a) / 2) (by omega)).1 (by omega)
      · exact (havoid ((y - a) / 2) (by omega)).2.1 (by omega)
      · exact (havoid ((z - a) / 2) (by omega)).2.2 (by omega)
    · rcases hthree with h | h | h
      · exact (havoid ((x - 1) / 3) (by omega)).1 (by omega)
      · exact (havoid ((y - 1) / 3) (by omega)).2.1 (by omega)
      · exact (havoid ((z - 1) / 3) (by omega)).2.2 (by omega)

#print axioms boundary_step
#print axioms triple_erase_free_iff

end Erdos142ThirdBoundary
