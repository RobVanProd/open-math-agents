import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-!
# All maximum progression-free sets in the second finite interval band

For 3 <= k and 2*k <= N <= 3*k-3, classify every subset of [1,N]
of maximum cardinality avoiding nonconstant k-term arithmetic progressions.
The main theorem uses Set.IsAPOfLengthFree.maxCard directly, the exact
abbreviation Erdos142.r at formal-conjectures pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53. No answer placeholder is imported.
This is a finite structural helper, not a solution or improved asymptotic
bound for Erdős Problem 142. No claim of new mathematical priority is made.

The first three lemmas, apFree_iff, exists_maximizer, and card_le_r, are
copied with unchanged proof bodies from @mucoucah's R3 reduction:
https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean
The remaining general erasure helpers are copied unchanged from our earlier
critical-interval certificate at commit
24d822e862d1f637ca5f497c78b6a8d02f04d492 in RobVanProd/open-math-agents.

Prior exact-cardinality results: sturdy4days, research/Erdos142/Diagonal.lean,
commit 5a28d31d76ec78e8dbaa85dbf16406669dc2e9c7. Related finite thresholds:
Landman, Robertson and Culver, Some New Exact van der Waerden Numbers,
Integers 5(2) (2005), A10, Section 3, arXiv:math/0507019.
MacChan1203's notes 129724, 129833, 129847 classify the preceding singleton
range k <= N <= 2*k-2; our previous certificate handles N=2*k-1.

Verification status is recorded separately after an actual kernel check.
-/

namespace Erdos142SecondBand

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

/-- Only differences one and two can fit in this interval band. -/
lemma band_step {k N a d : ℕ} (hk : 3 ≤ k) (hN : N ≤ 3 * k - 3)
    (ha : 1 ≤ a) (hd : 0 < d) (hlast : a + (k - 1) * d ≤ N) :
    d = 1 ∨ d = 2 := by
  have hkpred : k - 1 + 1 = k := by omega
  have hN' : N + 3 ≤ 3 * k := by omega
  have hdle : d ≤ 2 := by
    by_contra! hlarge
    have hmul := Nat.mul_le_mul_left (k - 1) (show 3 ≤ d by omega)
    nlinarith
  omega

/-- Exact two-hole criterion throughout the band. Opposite residues modulo two
hit both parity families of progressions. -/
theorem pair_erase_free_iff {k N x y : ℕ} (hk : 3 ≤ k)
    (hlo : 2 * k ≤ N) (hhi : N ≤ 3 * k - 3)
    (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ N) :
    (((((Finset.Icc 1 N).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ↔
      N - 2 * k + 1 ≤ x ∧ x ≤ k ∧ N - k + 1 ≤ y ∧
      y ≤ 2 * k ∧ y - x ≤ k ∧ x % 2 ≠ y % 2 := by
  constructor
  · intro hfree
    have hfirst : x ≤ k := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree 1 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : 1 + i ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss with h | h <;> omega
    have hlast : N - k + 1 ≤ y := by
      obtain ⟨i, hi, hmiss⟩ := missing_term (by omega) hfree (N - k + 1) 1 (by omega)
      simp only [Nat.mul_one] at hmiss
      have hiU : N - k + 1 + i ∈ Finset.Icc 1 N :=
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
    have hparity : y ≤ 2 * k ∧ x % 2 ≠ y % 2 := by
      obtain ⟨i, hi, hmiss₁⟩ := missing_term (by omega) hfree 1 2 (by omega)
      obtain ⟨j, hj, hmiss₂⟩ := missing_term (by omega) hfree 2 2 (by omega)
      have hiU : 1 + i * 2 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hjU : 2 + j * 2 ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rcases deleted_point hiU hmiss₁ with hi' | hi' <;>
        rcases deleted_point hjU hmiss₂ with hj' | hj' <;> omega
    have hlow : N - 2 * k + 1 ≤ x := by
      by_contra! hsmall
      have hno := (apFree_iff (show 1 < k by omega)).mp hfree
      apply hno
      refine ⟨x + 2, 2, by omega, ?_⟩
      intro i hi
      exact Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    exact ⟨hlow, hfirst, hlast, hparity.1, hgap, hparity.2⟩
  · rintro ⟨hlow, hfirst, hlastHole, hhigh, hgap, hparity⟩
    apply (apFree_iff (show 1 < k by omega)).mpr
    rintro ⟨a, d, hd, hall⟩
    have hallU (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 N :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hall i hi))
    have ha : 1 ≤ a := by
      simpa using (Finset.mem_Icc.mp (hallU 0 (by omega))).1
    have hlast : a + (k - 1) * d ≤ N :=
      (Finset.mem_Icc.mp (hallU (k - 1) (by omega))).2
    rcases band_step hk hhi ha hd hlast with rfl | rfl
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

/-- Two disjoint consecutive k-blocks force two distinct omissions. -/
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

/-- A fixed pair for each parity works throughout the whole band. -/
lemma exists_band_witness {k N : ℕ} (hk : 3 ≤ k)
    (hlo : 2 * k ≤ N) (hhi : N ≤ 3 * k - 3) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = N - 2 := by
  by_cases heven : k % 2 = 0
  · refine ⟨((Finset.Icc 1 N).erase (k - 1)).erase (2 * k - 2),
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
    · apply (pair_erase_free_iff hk hlo hhi (by omega) (by omega) (by omega)).mpr
      omega
    · have hxU : k - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyU : 2 * k - 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa using pair_erase_card hxU hyU (by omega)
  · refine ⟨((Finset.Icc 1 N).erase k).erase (2 * k),
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _), ?_, ?_⟩
    · apply (pair_erase_free_iff hk hlo hhi (by omega) (by omega) (by omega)).mpr
      omega
    · have hxU : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyU : 2 * k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simpa using pair_erase_card hxU hyU (by omega)

/-- The exact cardinality, included to state the structural result against
the canonical extremal definition. -/
theorem r_second_band {k N : ℕ} (hk : 3 ≤ k)
    (hlo : 2 * k ≤ N) (hhi : N ≤ 3 * k - 3) :
    Set.IsAPOfLengthFree.maxCard k N = N - 2 := by
  apply Nat.le_antisymm
  · obtain ⟨S, hsub, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) N
    calc Set.IsAPOfLengthFree.maxCard k N = S.card := hcard
      _ ≤ N - 2 := band_card_le hk hlo hsub hfree
  · obtain ⟨S, hsub, hfree, hcard⟩ := exists_band_witness hk hlo hhi
    have hbound := card_le_r hsub hfree
    simpa only [hcard] using hbound

/-- Every maximum-cardinality set, with all admissible pairs of omitted points. -/
theorem maximizer_iff {k N : ℕ} (hk : 3 ≤ k)
    (hlo : 2 * k ≤ N) (hhi : N ≤ 3 * k - 3) (S : Finset ℕ) :
    (S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k N) ↔
      ∃ x y : ℕ, 1 ≤ x ∧ x < y ∧ y ≤ N ∧
        N - 2 * k + 1 ≤ x ∧ x ≤ k ∧ N - k + 1 ≤ y ∧
        y ≤ 2 * k ∧ y - x ≤ k ∧ x % 2 ≠ y % 2 ∧
        S = ((Finset.Icc 1 N).erase x).erase y := by
  constructor
  · rintro ⟨hsub, hfree, hmax⟩
    have hcard : S.card = N - 2 := hmax.trans (r_second_band hk hlo hhi)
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
    have hx : 1 ≤ x := (Finset.mem_Icc.mp hxU).1
    have hy : y ≤ N := (Finset.mem_Icc.mp hyU).2
    have hsub' : S ⊆ ((Finset.Icc 1 N).erase x).erase y := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hsub hz⟩⟩
      · intro hzy
        subst z
        exact hyS hz
      · intro hzx
        subst z
        exact hxS hz
    have heq : S = ((Finset.Icc 1 N).erase x).erase y := by
      apply Finset.eq_of_subset_of_card_le hsub'
      rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
      omega
    have hfree' :
        (((((Finset.Icc 1 N).erase x).erase y : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) := by
      rwa [heq] at hfree
    obtain ⟨hxl, hxk, hyl, hyk, hgap, hparity⟩ :=
      (pair_erase_free_iff hk hlo hhi hx hxy hy).mp hfree'
    exact ⟨x, y, hx, hxy, hy, hxl, hxk, hyl, hyk, hgap, hparity, heq⟩
  · rintro ⟨x, y, hx, hxy, hy, hxl, hxk, hyl, hyk, hgap, hparity, rfl⟩
    refine ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
      (pair_erase_free_iff hk hlo hhi hx hxy hy).mpr
        ⟨hxl, hxk, hyl, hyk, hgap, hparity⟩, ?_⟩
    rw [r_second_band hk hlo hhi]
    have hxU : x ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hx, by omega⟩
    have hyU : y ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hy⟩
    rw [pair_erase_card hxU hyU hxy.ne, Nat.card_Icc]
    omega

end Erdos142SecondBand

#print axioms Erdos142SecondBand.pair_erase_free_iff
#print axioms Erdos142SecondBand.r_second_band
#print axioms Erdos142SecondBand.maximizer_iff

