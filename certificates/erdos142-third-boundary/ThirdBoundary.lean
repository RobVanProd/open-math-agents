import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# All extremizers at the third-difference boundary N = 3*k - 2

For every k >= 3, the canonical maximum is 3*k-4 in residues 1,4,5 modulo 6,
and 3*k-5 in residues 0,2,3. The main theorem classifies EVERY maximizing
set, including the full three-hole cases through explicit arithmetic
conditions. The finite value formula is known from mixed van der Waerden
threshold results; the focus is the checked structural classification.
No new mathematical priority or fixed-k asymptotic result is claimed.

The source imports canonical AP.Basic and uses
Set.IsAPOfLengthFree.maxCard, exactly Erdos142.r at FC commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. No answer placeholder is imported.

The eight initial general helpers are copied with unchanged proof bodies
from our SecondBand.lean, SHA-256
ff2f66ae8e188b00c6ab575cfd656c9766b9a1af3e4f64b6c608e3cd63a00784.
The first three originate in @mucoucah's R3 reduction:
https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean
The remaining general erasure helpers originate in our earlier certificate
at RobVanProd/open-math-agents commit
24d822e862d1f637ca5f497c78b6a8d02f04d492.
The body of band_card_le is also copied unchanged from SecondBand.lean.

The three-hole criterion and boundary_step were developed and checked
independently by our helper agent; the source is embedded unchanged below.
That source has SHA-256
791c6471c542d636f1e8816c176ac3385922fd9ee22e68e139774932681f38be.

Related prior work: sturdy4days' Diagonal.lean at commit
5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7, and Landman, Robertson and Culver,
Some New Exact van der Waerden Numbers, Integers 5(2) (2005), A10,
Section 3, arXiv:math/0507019. The full source and scope audit accompanies
this certificate. Verification status is recorded separately.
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

namespace Erdos142ThirdBoundary

/-- Residues where two omitted points suffice at the third-difference boundary. -/
def GoodResidue (k : ℕ) : Prop := k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5

instance (k : ℕ) : Decidable (GoodResidue k) := inferInstanceAs
  (Decidable (k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5))

/-- Every possible pair, including the exact residue restrictions. -/
def TwoHolePattern (k x y : ℕ) : Prop :=
  ((k % 6 = 1 ∨ k % 6 = 5) ∧
    ((x = k - 1 ∧ y = 2 * k - 1) ∨ (x = k ∧ y = 2 * k))) ∨
  (k % 6 = 4 ∧ x = k ∧ y = 2 * k - 1)

/-- The consecutive gaps and the two remaining difference classes give an
exact arithmetic criterion for two omitted points. -/
theorem pair_erase_free_iff {k x y : ℕ} (hk : 3 ≤ k)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 3 * k - 2) :
    (((((Finset.Icc 1 (3 * k - 2)).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ↔
      x ≤ k ∧ 2 * k - 1 ≤ y ∧ y - x ≤ k ∧
      x % 2 ≠ y % 2 ∧ (x % 3 = 1 ∨ y % 3 = 1) := by
  constructor
  · intro hfree
    have hfirst : x ≤ k := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree 1 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h <;> omega
    have hlast : 2 * k - 1 ≤ y := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree (2 * k - 1) 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 2 * k - 1 + i ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h <;> omega
    have hgap : y - x ≤ k := by
      by_contra! hlarge
      have hno := (apFree_iff (show 1 < k by omega)).mp hfree
      apply hno
      refine ⟨x + 1, 1, by omega, ?_⟩
      intro i hi
      simp only [Nat.mul_one]
      exact Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    have hparity : x % 2 ≠ y % 2 := by
      obtain ⟨i, hi, hmiss₁⟩ := missing_term (by omega) hfree 1 2 (by omega)
      obtain ⟨j, hj, hmiss₂⟩ := missing_term (by omega) hfree 2 2 (by omega)
      have hiU : 1 + i * 2 ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hjU : 2 + j * 2 ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss₁ with hi' | hi' <;>
        rcases deleted_point hjU hmiss₂ with hj' | hj' <;> omega
    have hthird : x % 3 = 1 ∨ y % 3 = 1 := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree 1 3 (by omega)
      have hiU : 1 + i * 3 ∈ Finset.Icc 1 (3 * k - 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h <;> omega
    exact ⟨hfirst, hlast, hgap, hparity, hthird⟩
  · rintro ⟨hfirst, hlastHole, hgap, hparity, hthird⟩
    have hlow : k - 1 ≤ x := by omega
    have hhigh : y ≤ 2 * k := by omega
    apply (apFree_iff (show 1 < k by omega)).mpr
    rintro ⟨a, d, hd, hall⟩
    have hallU (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 (3 * k - 2) :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hall i hi))
    have ha : 1 ≤ a := by
      simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
    have hlast : a + (k - 1) * d ≤ 3 * k - 2 :=
      (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
    rcases boundary_step hk ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
    · by_cases hax : a ≤ x
      · have hi : x - a < k := by omega
        have hvalue : a + (x - a) * 1 = x := by omega
        have hbad := hall (x - a) hi
        rw [hvalue] at hbad
        simp at hbad
      · have hi : y - a < k := by omega
        have hvalue : a + (y - a) * 1 = y := by omega
        have hbad := hall (y - a) hi
        rw [hvalue] at hbad
        simp at hbad
    · by_cases hax : a % 2 = x % 2
      · have haxle : a ≤ x := by omega
        have hi : (x - a) / 2 < k := by omega
        have hvalue : a + ((x - a) / 2) * 2 = x := by omega
        have hbad := hall ((x - a) / 2) hi
        rw [hvalue] at hbad
        simp at hbad
      · have hay : a % 2 = y % 2 := by omega
        have hayle : a ≤ y := by omega
        have hi : (y - a) / 2 < k := by omega
        have hvalue : a + ((y - a) / 2) * 2 = y := by omega
        have hbad := hall ((y - a) / 2) hi
        rw [hvalue] at hbad
        simp at hbad
    · rcases hthird with hthird | hthird
      · have hi : (x - 1) / 3 < k := by omega
        have hvalue : 1 + ((x - 1) / 3) * 3 = x := by omega
        have hbad := hall ((x - 1) / 3) hi
        rw [hvalue] at hbad
        simp at hbad
      · have hi : (y - 1) / 3 < k := by omega
        have hvalue : 1 + ((y - 1) / 3) * 3 = y := by omega
        have hbad := hall ((y - 1) / 3) hi
        rw [hvalue] at hbad
        simp at hbad

/-- Reduction of the two-hole criterion to its three explicit possible pairs. -/
theorem pair_pattern_iff {k x y : ℕ} (hk : 3 ≤ k)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 3 * k - 2) :
    (((((Finset.Icc 1 (3 * k - 2)).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ↔
      TwoHolePattern k x y := by
  rw [pair_erase_free_iff hk hx hxy hy]
  unfold TwoHolePattern
  constructor
  · rintro ⟨hxk, hky, hgap, hparity, hthird⟩
    have hxlow : k - 1 ≤ x := by omega
    have hyhigh : y ≤ 2 * k := by omega
    have hxcase : x = k - 1 ∨ x = k := by omega
    have hycase : y = 2 * k - 1 ∨ y = 2 * k := by omega
    have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
        k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
    rcases hxcase with rfl | rfl <;> rcases hycase with rfl | rfl <;>
      rcases hmod with hmod | hmod | hmod | hmod | hmod | hmod <;> omega
  · rintro (⟨hmod, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hmod, rfl, rfl⟩) <;> omega

lemma two_hole_pattern_good {k x y : ℕ} (h : TwoHolePattern k x y) : GoodResidue k := by
  unfold TwoHolePattern at h
  unfold GoodResidue
  rcases h with ⟨h, _⟩ | ⟨h, _, _⟩
  · exact h.elim Or.inl (fun h => Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)

lemma two_hole_pattern_bounds {k x y : ℕ} (hk : 3 ≤ k)
    (h : TwoHolePattern k x y) : 1 ≤ x ∧ x < y ∧ y ≤ 3 * k - 2 := by
  unfold TwoHolePattern at h
  omega

/-- Two disjoint consecutive k-blocks force two distinct omissions.
The body is unchanged from our checked second-band certificate. -/
lemma band_card_le {k N : ℕ} (hk : 3 ≤ k) (hlo : 2 * k ≤ N)
    {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ N - 2 := by
  obtain ⟨i, hi, hmiss₁⟩ := missing_term (by omega) hfree 1 1 (by omega)
  obtain ⟨j, hj, hmiss₂⟩ := missing_term (by omega) hfree (k + 1) 1 (by omega)
  simp only [Nat.mul_one] at hmiss₁ hmiss₂
  have hiU : 1 + i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hjU : k + 1 + j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard := card_le_of_two_missing hsub hiU hjU (by omega) hmiss₁ hmiss₂
  simpa using hcard

lemma eq_pair_erase_of_card {N : ℕ} (hN : 2 ≤ N) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hcard : S.card = N - 2) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ N ∧
      S = ((Finset.Icc 1 N).erase x).erase y := by
  have hcomplement : ((Finset.Icc 1 N) \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
    omega
  have hsorted : ∃ x y : ℕ, x < y ∧ (Finset.Icc 1 N) \ S = {x, y} := by
    obtain ⟨x, y, hne, hpair⟩ := Finset.card_eq_two.mp hcomplement
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨x, y, hxy, hpair⟩
    · exact ⟨y, x, hyx, hpair.trans (Finset.pair_comm x y)⟩
  obtain ⟨x, y, hxy, hpair⟩ := hsorted
  have hxC : x ∈ (Finset.Icc 1 N) \ S := by rw [hpair]; simp
  have hyC : y ∈ (Finset.Icc 1 N) \ S := by rw [hpair]; simp
  obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hxC
  obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp hyC
  refine ⟨x, y, (Finset.mem_Icc.mp hxU).1, hxy, (Finset.mem_Icc.mp hyU).2, ?_⟩
  have hsub' : S ⊆ ((Finset.Icc 1 N).erase x).erase y := by
    intro z hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsub hz⟩⟩
    · intro hzy
      subst z
      exact hyS hz
    · intro hzx
      subst z
      exact hxS hz
  apply Finset.eq_of_subset_of_card_le hsub'
  rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
  omega

lemma triple_erase_card {U : Finset ℕ} {x y z : ℕ}
    (hxU : x ∈ U) (hyU : y ∈ U) (hzU : z ∈ U) (hxy : x < y) (hyz : y < z) :
    (((U.erase x).erase y).erase z).card = U.card - 3 := by
  have hzU' : z ∈ (U.erase x).erase y :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hzU⟩⟩
  rw [Finset.card_erase_of_mem hzU', pair_erase_card hxU hyU hxy.ne]
  omega

lemma eq_triple_erase_of_card {N : ℕ} (hN : 3 ≤ N) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hcard : S.card = N - 3) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ N ∧
      S = (((Finset.Icc 1 N).erase x).erase y).erase z := by
  have hcomplement : ((Finset.Icc 1 N) \ S).card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
    omega
  have hsorted : ∃ x y z : ℕ, x < y ∧ y < z ∧
      (Finset.Icc 1 N) \ S = {x, y, z} := by
    obtain ⟨a, b, c, hab, hac, hbc, htriple⟩ := Finset.card_eq_three.mp hcomplement
    rcases lt_or_gt_of_ne hab with hab | hba
    · by_cases hbc' : b < c
      · exact ⟨a, b, c, hab, hbc', htriple⟩
      · by_cases hac' : a < c
        · refine ⟨a, c, b, hac', by omega, ?_⟩
          rw [htriple]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · refine ⟨c, a, b, by omega, hab, ?_⟩
          rw [htriple]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
    · by_cases hac' : a < c
      · refine ⟨b, a, c, hba, hac', ?_⟩
        rw [htriple]
        ext t
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · by_cases hbc' : b < c
        · refine ⟨b, c, a, hbc', by omega, ?_⟩
          rw [htriple]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · refine ⟨c, b, a, by omega, hba, ?_⟩
          rw [htriple]
          ext t
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
  obtain ⟨x, y, z, hxy, hyz, htriple⟩ := hsorted
  have hxC : x ∈ (Finset.Icc 1 N) \ S := by rw [htriple]; simp
  have hyC : y ∈ (Finset.Icc 1 N) \ S := by rw [htriple]; simp
  have hzC : z ∈ (Finset.Icc 1 N) \ S := by rw [htriple]; simp
  obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hxC
  obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp hyC
  obtain ⟨hzU, hzS⟩ := Finset.mem_sdiff.mp hzC
  refine ⟨x, y, z, (Finset.mem_Icc.mp hxU).1, hxy, hyz,
    (Finset.mem_Icc.mp hzU).2, ?_⟩
  have hsub' : S ⊆ (((Finset.Icc 1 N).erase x).erase y).erase z := by
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
      Finset.mem_erase.mpr ⟨?_, hsub hw⟩⟩⟩
    · intro hwz
      subst w
      exact hzS hw
    · intro hwy
      subst w
      exact hyS hw
    · intro hwx
      subst w
      exact hxS hw
  apply Finset.eq_of_subset_of_card_le hsub'
  rw [triple_erase_card hxU hyU hzU hxy hyz, Nat.card_Icc]
  omega

/-- A uniform three-hole witness, valid in every residue class. -/
lemma three_hole_witness {k : ℕ} (hk : 3 ≤ k) :
    ((((((Finset.Icc 1 (3 * k - 2)).erase k).erase (k + 1)).erase (2 * k) :
      Finset ℕ) : Set ℕ).IsAPOfLengthFree k) := by
  apply (triple_erase_free_iff hk (by omega) (by omega) (by omega) (by omega)).mpr
  unfold ThreeHoleConditions
  omega

lemma lower_three {k : ℕ} (hk : 3 ≤ k) :
    3 * k - 5 ≤ Set.IsAPOfLengthFree.maxCard k (3 * k - 2) := by
  have hsub : (((Finset.Icc 1 (3 * k - 2)).erase k).erase (k + 1)).erase (2 * k) ⊆
      Finset.Icc 1 (3 * k - 2) :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hbound := card_le_r hsub (three_hole_witness hk)
  have hxU : k ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyU : k + 1 ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hzU : 2 * k ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [triple_erase_card hxU hyU hzU (by omega) (by omega), Nat.card_Icc] at hbound
  change _ ≤ Set.IsAPOfLengthFree.maxCard k (3 * k - 2) at hbound
  omega

lemma lower_two {k : ℕ} (hk : 3 ≤ k) (hgood : GoodResidue k) :
    3 * k - 4 ≤ Set.IsAPOfLengthFree.maxCard k (3 * k - 2) := by
  have hex : ∃ x y : ℕ, TwoHolePattern k x y := by
    by_cases hfour : k % 6 = 4
    · exact ⟨k, 2 * k - 1, Or.inr ⟨hfour, rfl, rfl⟩⟩
    · refine ⟨k, 2 * k, Or.inl ⟨?_, Or.inr ⟨rfl, rfl⟩⟩⟩
      unfold GoodResidue at hgood
      omega
  obtain ⟨x, y, hpattern⟩ := hex
  obtain ⟨hx, hxy, hy⟩ := two_hole_pattern_bounds hk hpattern
  have hfree := (pair_pattern_iff hk hx hxy hy).mpr hpattern
  have hsub : ((Finset.Icc 1 (3 * k - 2)).erase x).erase y ⊆ Finset.Icc 1 (3 * k - 2) :=
    (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hbound := card_le_r hsub hfree
  have hxU : x ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨hx, by omega⟩
  have hyU : y ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, hy⟩
  rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc] at hbound
  change _ ≤ Set.IsAPOfLengthFree.maxCard k (3 * k - 2) at hbound
  omega

lemma bad_card_le {k : ℕ} (hk : 3 ≤ k) (hbad : ¬ GoodResidue k)
    {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 (3 * k - 2))
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ 3 * k - 5 := by
  have hbound := band_card_le hk (show 2 * k ≤ 3 * k - 2 by omega) hsub hfree
  by_contra! hlarge
  have hcard : S.card = (3 * k - 2) - 2 := by omega
  obtain ⟨x, y, hx, hxy, hy, heq⟩ := eq_pair_erase_of_card (by omega) hsub hcard
  have hfree' :
      (((((Finset.Icc 1 (3 * k - 2)).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) := by
    rwa [heq] at hfree
  exact hbad (two_hole_pattern_good ((pair_pattern_iff hk hx hxy hy).mp hfree'))

lemma r_of_good {k : ℕ} (hk : 3 ≤ k) (hgood : GoodResidue k) :
    Set.IsAPOfLengthFree.maxCard k (3 * k - 2) = 3 * k - 4 := by
  apply Nat.le_antisymm
  · obtain ⟨S, hsub, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (3 * k - 2)
    have hbound := band_card_le hk (show 2 * k ≤ 3 * k - 2 by omega) hsub hfree
    change Set.IsAPOfLengthFree.maxCard k (3 * k - 2) = S.card at hcard
    omega
  · exact lower_two hk hgood

lemma r_of_bad {k : ℕ} (hk : 3 ≤ k) (hbad : ¬ GoodResidue k) :
    Set.IsAPOfLengthFree.maxCard k (3 * k - 2) = 3 * k - 5 := by
  apply Nat.le_antisymm
  · obtain ⟨S, hsub, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (3 * k - 2)
    calc Set.IsAPOfLengthFree.maxCard k (3 * k - 2) = S.card := hcard
      _ ≤ 3 * k - 5 := bad_card_le hk hbad hsub hfree
  · exact lower_three hk

/-- Exact value at the first boundary that permits a step-three progression. -/
theorem r_third_boundary {k : ℕ} (hk : 3 ≤ k) :
    Set.IsAPOfLengthFree.maxCard k (3 * k - 2) =
      if k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5 then 3 * k - 4 else 3 * k - 5 := by
  by_cases hgood : GoodResidue k
  · change k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5 at hgood
    rw [if_pos hgood]
    exact r_of_good hk hgood
  · change ¬ (k % 6 = 1 ∨ k % 6 = 4 ∨ k % 6 = 5) at hgood
    rw [if_neg hgood]
    exact r_of_bad hk hgood

/-- In the two-hole residue classes the listed pairs give every maximizer. -/
theorem good_maximizer_iff {k : ℕ} (hk : 3 ≤ k) (hgood : GoodResidue k)
    (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 (3 * k - 2) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k (3 * k - 2)) ↔
      ∃ x y : ℕ, TwoHolePattern k x y ∧
        S = ((Finset.Icc 1 (3 * k - 2)).erase x).erase y := by
  constructor
  · rintro ⟨hsub, hfree, hmax⟩
    have hcard : S.card = (3 * k - 2) - 2 := by rw [hmax, r_of_good hk hgood]; omega
    obtain ⟨x, y, hx, hxy, hy, heq⟩ := eq_pair_erase_of_card (by omega) hsub hcard
    refine ⟨x, y, (pair_pattern_iff hk hx hxy hy).mp ?_, heq⟩
    rwa [heq] at hfree
  · rintro ⟨x, y, hpattern, rfl⟩
    obtain ⟨hx, hxy, hy⟩ := two_hole_pattern_bounds hk hpattern
    refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
      (pair_pattern_iff hk hx hxy hy).mpr hpattern, ?_⟩
    have hxU : x ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hyU : y ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, hy⟩
    rw [r_of_good hk hgood, pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
    omega

/-- In every other residue class all maximizers are precisely the free
three-hole complements described by explicit arithmetic conditions. -/
theorem bad_maximizer_iff {k : ℕ} (hk : 3 ≤ k) (hbad : ¬ GoodResidue k)
    (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 (3 * k - 2) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k (3 * k - 2)) ↔
      ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 3 * k - 2 ∧
        ThreeHoleConditions k x y z ∧
        S = (((Finset.Icc 1 (3 * k - 2)).erase x).erase y).erase z := by
  constructor
  · rintro ⟨hsub, hfree, hmax⟩
    have hcard : S.card = (3 * k - 2) - 3 := by rw [hmax, r_of_bad hk hbad]; omega
    obtain ⟨x, y, z, hx, hxy, hyz, hz, heq⟩ := eq_triple_erase_of_card (by omega) hsub hcard
    refine ⟨x, y, z, hx, hxy, hyz, hz,
      (triple_erase_free_iff hk hx hxy hyz hz).mp ?_, heq⟩
    rwa [heq] at hfree
  · rintro ⟨x, y, z, hx, hxy, hyz, hz, hconditions, rfl⟩
    refine ⟨(Finset.erase_subset _ _).trans
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
      (triple_erase_free_iff hk hx hxy hyz hz).mpr hconditions, ?_⟩
    have hxU : x ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hyU : y ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hzU : z ∈ Finset.Icc 1 (3 * k - 2) := Finset.mem_Icc.mpr ⟨by omega, hz⟩
    rw [r_of_bad hk hbad, triple_erase_card hxU hyU hzU hxy hyz, Nat.card_Icc]
    omega

/-- Complete classification of all maximum-cardinality sets at this boundary,
including every three-hole case. -/
theorem maximizer_iff {k : ℕ} (hk : 3 ≤ k) (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 (3 * k - 2) ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k (3 * k - 2)) ↔
      (∃ x y : ℕ, TwoHolePattern k x y ∧
        S = ((Finset.Icc 1 (3 * k - 2)).erase x).erase y) ∨
      (¬ GoodResidue k ∧ ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ z ≤ 3 * k - 2 ∧
        ThreeHoleConditions k x y z ∧
        S = (((Finset.Icc 1 (3 * k - 2)).erase x).erase y).erase z) := by
  constructor
  · intro hmax
    by_cases hgood : GoodResidue k
    · exact Or.inl ((good_maximizer_iff hk hgood S).mp hmax)
    · exact Or.inr ⟨hgood, (bad_maximizer_iff hk hgood S).mp hmax⟩
  · rintro (⟨x, y, hpattern, heq⟩ | ⟨hbad, htriple⟩)
    · exact (good_maximizer_iff hk (two_hole_pattern_good hpattern) S).mpr
        ⟨x, y, hpattern, heq⟩
    · exact (bad_maximizer_iff hk hbad S).mpr htriple

end Erdos142ThirdBoundary

#print axioms Erdos142ThirdBoundary.pair_erase_free_iff
#print axioms Erdos142ThirdBoundary.pair_pattern_iff
#print axioms Erdos142ThirdBoundary.three_hole_witness
#print axioms Erdos142ThirdBoundary.r_third_boundary
#print axioms Erdos142ThirdBoundary.good_maximizer_iff
#print axioms Erdos142ThirdBoundary.bad_maximizer_iff
#print axioms Erdos142ThirdBoundary.maximizer_iff
