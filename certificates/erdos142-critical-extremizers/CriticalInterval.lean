import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# Exact progression-free maxima at the first parity-sensitive boundary

This proves finite special cases and classifies maximizers for the canonical
Set.IsAPOfLengthFree.maxCard definition. At the event source pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53, Erdos142.r is exactly the
abbreviation Set.IsAPOfLengthFree.maxCard. No alternative extremal function
or extra hypothesis is introduced here. Importing AP.Basic directly avoids
unrelated placeholder declarations and the umbrella dependency graph.
This does not assert an asymptotic formula or a solution of Erdős Problem 142.

The value formulas are already covered by sturdy4days' broader diagonal
family (research/Erdos142/Diagonal.lean, commit
5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7), apart from small cases.
MacChan1203's board notes 129724/129833/129847 classify maximizers below
this boundary, at k <= N <= 2*k-2. These contributions informed the scope
of the present structural extension; no global novelty claim is made.

The first three lemmas, apFree_iff, exists_maximizer, and card_le_r, are
copied from @mucoucah's reduction Erdos142.erdos_142.variants.lower.R3,
retrieved at upstream commit 34b452fada8ed7cfc76cde31d4e97527a191e454:
https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean
Their names are placed in this certificate's namespace; their bodies are unchanged.

Kernel-checked with Lean 4.33.1, formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53, and Mathlib at
0df444a360eaa60ab8c11dca51a86af692955474. All five final declarations
use only propext, Classical.choice, and Quot.sound.
-/

namespace Erdos142CriticalInterval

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


/-- Only consecutive progressions and the odd-number progression fit. -/
lemma critical_interval_step {k a d : ℕ} (hk : 2 ≤ k)
    (ha : 1 ≤ a) (hd : 0 < d)
    (hlast : a + (k - 1) * d ≤ 2 * k - 1) :
    (d = 1 ∧ a ≤ k) ∨ (d = 2 ∧ a = 1) := by
  have hkpred : k - 1 + 1 = k := by omega
  have hspan : (2 * k - 1) + 1 = 2 * k := by omega
  have hdle : d ≤ 2 := by
    by_contra! hlarge
    have hmul := Nat.mul_le_mul_left (k - 1) (show 3 ≤ d by omega)
    nlinarith
  have hd_cases : d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl
  · left
    constructor
    · rfl
    · nlinarith
  · right
    constructor
    · rfl
    · nlinarith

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

/-- Deleting the odd center meets every possible progression. -/
lemma odd_critical_witness {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    (((Finset.Icc 1 (2 * k - 1)).erase k : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff (show 1 < k by omega)).mpr
  rintro ⟨a, d, hd, hall⟩
  have hallU (i : ℕ) (hi : i < k) :
      a + i * d ∈ Finset.Icc 1 (2 * k - 1) :=
    Finset.mem_of_mem_erase (hall i hi)
  have ha : 1 ≤ a := by
    simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
  have hlast : a + (k - 1) * d ≤ 2 * k - 1 :=
    (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
  rcases critical_interval_step hk ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
  · have hi : k - a < k := by omega
    have hvalue : a + (k - a) * 1 = k := by omega
    have hbad := hall (k - a) hi
    rw [hvalue] at hbad
    simp at hbad
  · obtain ⟨t, ht⟩ := hodd
    have hi : t < k := by omega
    have hvalue : 1 + t * 2 = k := by omega
    have hbad := hall t hi
    rw [hvalue] at hbad
    simp at hbad

/-- For an even center, deleting it and the next odd point suffices. -/
lemma even_critical_witness {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    ((((Finset.Icc 1 (2 * k - 1)).erase k).erase (k + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff (show 1 < k by omega)).mpr
  rintro ⟨a, d, hd, hall⟩
  have hallU (i : ℕ) (hi : i < k) :
      a + i * d ∈ Finset.Icc 1 (2 * k - 1) :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hall i hi))
  have ha : 1 ≤ a := by
    simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
  have hlast : a + (k - 1) * d ≤ 2 * k - 1 :=
    (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
  rcases critical_interval_step hk ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
  · have hi : k - a < k := by omega
    have hvalue : a + (k - a) * 1 = k := by omega
    have hbad := hall (k - a) hi
    rw [hvalue] at hbad
    simp at hbad
  · obtain ⟨t, ht⟩ := heven
    have hi : t < k := by omega
    have hvalue : 1 + t * 2 = k + 1 := by omega
    have hbad := hall t hi
    rw [hvalue] at hbad
    simp at hbad

/-- At least one point must be missing from the first consecutive progression. -/
lemma critical_card_le {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 (2 * k - 1))
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ 2 * k - 2 := by
  obtain ⟨i, hi, hmiss⟩ := missing_term hk hfree 1 1 (by omega)
  have hxU : 1 + i ∈ Finset.Icc 1 (2 * k - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hxS : 1 + i ∉ S := by simpa using hmiss
  have hcard := card_le_of_missing hsub hxU hxS
  simp only [Nat.card_Icc] at hcard
  omega

/-- The first and last consecutive progressions and the odd progression
force two distinct omissions when the center is even. -/
lemma even_critical_card_le {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 (2 * k - 1))
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ 2 * k - 3 := by
  have hbound (x y : ℕ)
      (hxU : x ∈ Finset.Icc 1 (2 * k - 1))
      (hyU : y ∈ Finset.Icc 1 (2 * k - 1))
      (hxy : x ≠ y) (hxS : x ∉ S) (hyS : y ∉ S) :
      S.card ≤ 2 * k - 3 := by
    have hcard := card_le_of_two_missing hsub hxU hyU hxy hxS hyS
    simp only [Nat.card_Icc] at hcard
    omega
  obtain ⟨i, hi, hxS⟩ := missing_term hk hfree 1 1 (by omega)
  obtain ⟨j, hj, hyS⟩ := missing_term hk hfree k 1 (by omega)
  simp only [Nat.mul_one] at hxS hyS
  have hxU : 1 + i ∈ Finset.Icc 1 (2 * k - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyU : k + j ∈ Finset.Icc 1 (2 * k - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  by_cases hxy : 1 + i = k + j
  · have hxk : 1 + i = k := by omega
    obtain ⟨t, ht, hzS⟩ := missing_term hk hfree 1 2 (by omega)
    have hzU : 1 + t * 2 ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hxz : 1 + i ≠ 1 + t * 2 := by
      obtain ⟨q, hq⟩ := heven
      intro h
      omega
    exact hbound (1 + i) (1 + t * 2) hxU hzU hxz hxS hzS
  · exact hbound (1 + i) (k + j) hxU hyU hxy hxS hyS

/-- Exact critical-interval maximum for every odd progression length at least two. -/
theorem r_at_critical_of_odd {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) :
    Set.IsAPOfLengthFree.maxCard k (2 * k - 1) = 2 * k - 2 := by
  apply le_antisymm
  · obtain ⟨S, hsub, hfree, hcard⟩ :=
      exists_maximizer (show 1 < k by omega) (2 * k - 1)
    change r k (2 * k - 1) ≤ 2 * k - 2
    rw [hcard]
    exact critical_card_le hk hsub hfree
  · change 2 * k - 2 ≤ r k (2 * k - 1)
    have hsub : (Finset.Icc 1 (2 * k - 1)).erase k ⊆
        Finset.Icc 1 (2 * k - 1) := Finset.erase_subset _ _
    have hcard := card_le_r hsub (odd_critical_witness hk hodd)
    have hkU : k ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hkU, Nat.card_Icc] at hcard
    omega

/-- Exact critical-interval maximum for every even progression length at least two. -/
theorem r_at_critical_of_even {k : ℕ} (hk : 2 ≤ k) (heven : Even k) :
    Set.IsAPOfLengthFree.maxCard k (2 * k - 1) = 2 * k - 3 := by
  apply le_antisymm
  · obtain ⟨S, hsub, hfree, hcard⟩ :=
      exists_maximizer (show 1 < k by omega) (2 * k - 1)
    change r k (2 * k - 1) ≤ 2 * k - 3
    rw [hcard]
    exact even_critical_card_le hk heven hsub hfree
  · change 2 * k - 3 ≤ r k (2 * k - 1)
    have hsub : ((Finset.Icc 1 (2 * k - 1)).erase k).erase (k + 1) ⊆
        Finset.Icc 1 (2 * k - 1) :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hcard := card_le_r hsub (even_critical_witness hk heven)
    have hkU : k ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1U : k + 1 ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1U' : k + 1 ∈ (Finset.Icc 1 (2 * k - 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, hk1U⟩
    rw [Finset.card_erase_of_mem hk1U', Finset.card_erase_of_mem hkU,
      Nat.card_Icc] at hcard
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

/-- Exact criterion for two deletions to meet every progression at the boundary.
The gap condition y-x <= k prevents an intact consecutive window between them;
the parity condition meets the unique step-two progression. -/
theorem pair_erase_free_iff {k x y : ℕ} (hk : 2 ≤ k)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ 2 * k - 1) :
    (((((Finset.Icc 1 (2 * k - 1)).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ↔
      x ≤ k ∧ k ≤ y ∧ y - x ≤ k ∧ (Odd x ∨ Odd y) := by
  constructor
  · intro hfree
    have hfirst : x ≤ k := by
      obtain ⟨i, hi, hmiss⟩ := missing_term hk hfree 1 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 1 + i ∈ Finset.Icc 1 (2 * k - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h <;> omega
    have hlast : k ≤ y := by
      obtain ⟨i, hi, hmiss⟩ := missing_term hk hfree k 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : k + i ∈ Finset.Icc 1 (2 * k - 1) :=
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
    have hparity : Odd x ∨ Odd y := by
      obtain ⟨i, hi, hmiss⟩ := missing_term hk hfree 1 2 (by omega)
      have hiU : 1 + i * 2 ∈ Finset.Icc 1 (2 * k - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h
      · left
        exact ⟨i, by omega⟩
      · right
        exact ⟨i, by omega⟩
    exact ⟨hfirst, hlast, hgap, hparity⟩
  · rintro ⟨hxk, hky, hgap, hparity⟩
    apply (apFree_iff (show 1 < k by omega)).mpr
    rintro ⟨a, d, hd, hall⟩
    have hallU (i : ℕ) (hi : i < k) :
        a + i * d ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hall i hi))
    have ha : 1 ≤ a := by
      simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
    have hlast : a + (k - 1) * d ≤ 2 * k - 1 :=
      (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
    rcases critical_interval_step hk ha hd hlast with ⟨rfl, hak⟩ | ⟨rfl, rfl⟩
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
    · rcases hparity with hodd | hodd
      · obtain ⟨i, hi⟩ := hodd
        have hik : i < k := by omega
        have hvalue : 1 + i * 2 = x := by omega
        have hbad := hall i hik
        rw [hvalue] at hbad
        simp at hbad
      · obtain ⟨i, hi⟩ := hodd
        have hik : i < k := by omega
        have hvalue : 1 + i * 2 = y := by omega
        have hbad := hall i hik
        rw [hvalue] at hbad
        simp at hbad

/-- Every odd-length maximizer at the boundary is the interval with its center
removed. This characterizes all maximizers, not just an example of one. -/
theorem odd_maximizer_iff {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k)
    (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 (2 * k - 1) ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k (2 * k - 1)) ↔
      S = (Finset.Icc 1 (2 * k - 1)).erase k := by
  constructor
  · rintro ⟨hsub, hfree, hmax⟩
    have hcard : S.card = 2 * k - 2 :=
      hmax.trans (r_at_critical_of_odd hk hodd)
    have hcomplement : ((Finset.Icc 1 (2 * k - 1)) \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomplement
    have hsingle (z : ℕ) (hzU : z ∈ Finset.Icc 1 (2 * k - 1))
        (hzS : z ∉ S) : z = x := by
      have hmem : z ∈ (Finset.Icc 1 (2 * k - 1)) \ S :=
        Finset.mem_sdiff.mpr ⟨hzU, hzS⟩
      rw [hx] at hmem
      exact Finset.mem_singleton.mp hmem
    obtain ⟨i, hi, hmiss₁⟩ := missing_term hk hfree 1 1 (by omega)
    obtain ⟨j, hj, hmiss₂⟩ := missing_term hk hfree k 1 (by omega)
    simp only [Nat.mul_one] at hmiss₁ hmiss₂
    have hix : 1 + i = x := hsingle _
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmiss₁
    have hjx : k + j = x := hsingle _
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmiss₂
    have hxk : x = k := by omega
    have hkS : k ∉ S := by
      have hmissing : x ∈ (Finset.Icc 1 (2 * k - 1)) \ S := by
        rw [hx]
        simp
      simpa [hxk] using (Finset.mem_sdiff.mp hmissing).2
    have hsub' : S ⊆ (Finset.Icc 1 (2 * k - 1)).erase k := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, hsub hz⟩
      intro hzk
      subst z
      exact hkS hz
    apply Finset.eq_of_subset_of_card_le hsub'
    have hkU : k ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hkU, Nat.card_Icc]
    omega
  · rintro rfl
    refine ⟨Finset.erase_subset _ _, odd_critical_witness hk hodd, ?_⟩
    rw [r_at_critical_of_odd hk hodd]
    have hkU : k ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hkU, Nat.card_Icc]
    omega

/-- Exact classification of all even-length maximizers at the boundary. -/
theorem even_maximizer_iff {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 (2 * k - 1) ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k (2 * k - 1)) ↔
      ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ 2 * k - 1 ∧
        x ≤ k ∧ k ≤ y ∧ y - x ≤ k ∧ (Odd x ∨ Odd y) ∧
        S = ((Finset.Icc 1 (2 * k - 1)).erase x).erase y := by
  constructor
  · rintro ⟨hsub, hfree, hmax⟩
    have hcard : S.card = 2 * k - 3 :=
      hmax.trans (r_at_critical_of_even hk heven)
    have hcomplement : ((Finset.Icc 1 (2 * k - 1)) \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc]
      omega
    have hsorted : ∃ x y : ℕ, x < y ∧
        (Finset.Icc 1 (2 * k - 1)) \ S = {x, y} := by
      obtain ⟨x, y, hne, hpair⟩ := Finset.card_eq_two.mp hcomplement
      rcases lt_or_gt_of_ne hne with hxy | hyx
      · exact ⟨x, y, hxy, hpair⟩
      · exact ⟨y, x, hyx, hpair.trans (Finset.pair_comm x y)⟩
    obtain ⟨x, y, hxy, hpair⟩ := hsorted
    have hxC : x ∈ (Finset.Icc 1 (2 * k - 1)) \ S := by
      rw [hpair]
      simp
    have hyC : y ∈ (Finset.Icc 1 (2 * k - 1)) \ S := by
      rw [hpair]
      simp
    obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hxC
    obtain ⟨hyU, hyS⟩ := Finset.mem_sdiff.mp hyC
    have hx : 1 ≤ x := (Finset.mem_Icc.mp hxU).1
    have hy : y ≤ 2 * k - 1 := (Finset.mem_Icc.mp hyU).2
    have hsub' : S ⊆ ((Finset.Icc 1 (2 * k - 1)).erase x).erase y := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsub hz⟩⟩
      · intro hzy
        subst z
        exact hyS hz
      · intro hzx
        subst z
        exact hxS hz
    have heq : S = ((Finset.Icc 1 (2 * k - 1)).erase x).erase y := by
      apply Finset.eq_of_subset_of_card_le hsub'
      rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
      omega
    have hfree' :
        (((((Finset.Icc 1 (2 * k - 1)).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) := by
      rwa [heq] at hfree
    obtain ⟨hxk, hky, hgap, hparity⟩ :=
      (pair_erase_free_iff hk hx hxy hy).mp hfree'
    exact ⟨x, y, hx, hxy, hy, hxk, hky, hgap, hparity, heq⟩
  · rintro ⟨x, y, hx, hxy, hy, hxk, hky, hgap, hparity, rfl⟩
    refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
      (pair_erase_free_iff hk hx hxy hy).mpr ⟨hxk, hky, hgap, hparity⟩, ?_⟩
    rw [r_at_critical_of_even hk heven]
    have hxU : x ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hyU : y ∈ Finset.Icc 1 (2 * k - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, hy⟩
    rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
    omega

end Erdos142CriticalInterval

#print axioms Erdos142CriticalInterval.r_at_critical_of_odd
#print axioms Erdos142CriticalInterval.r_at_critical_of_even
#print axioms Erdos142CriticalInterval.pair_erase_free_iff
#print axioms Erdos142CriticalInterval.odd_maximizer_iff
#print axioms Erdos142CriticalInterval.even_maximizer_iff
