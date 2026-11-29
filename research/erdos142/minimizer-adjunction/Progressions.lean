import Mathlib

namespace Erdos142Adjunction

open Finset

def progressions (N : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ Icc 1 N).filter (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)

def tripleVertices (w : ℕ × ℕ) : Finset ℕ :=
  {w.1, w.1 + w.2, w.1 + 2 * w.2}

def apEdges (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  (progressions N A).image tripleVertices

theorem mem_progressions {N : ℕ} {U : Finset ℕ} {w : ℕ × ℕ} :
    w ∈ progressions N U ↔
      w.1 ∈ U ∧ 1 ≤ w.2 ∧ w.2 ≤ N ∧
        w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U := by
  simp only [progressions, mem_filter, mem_product, mem_Icc]
  tauto

theorem tripleVertices_subset_iff {w : ℕ × ℕ} {U : Finset ℕ} :
    tripleVertices w ⊆ U ↔
      w.1 ∈ U ∧ w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U := by
  simp only [tripleVertices, insert_subset_iff, singleton_subset_iff]

theorem tripleVertices_card {w : ℕ × ℕ} (h : 0 < w.2) :
    (tripleVertices w).card = 3 := by
  have h01 : w.1 ≠ w.1 + w.2 := by omega
  have h02 : w.1 ≠ w.1 + 2 * w.2 := by omega
  have h12 : w.1 + w.2 ≠ w.1 + 2 * w.2 := by omega
  have h0 : w.1 ∉ ({w.1 + w.2, w.1 + 2 * w.2} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]
  have h1 : w.1 + w.2 ∉ ({w.1 + 2 * w.2} : Finset ℕ) := by
    simpa only [mem_singleton] using h12
  rw [tripleVertices, card_insert_of_notMem h0, card_insert_of_notMem h1, card_singleton]

theorem tripleVertices_injective {w v : ℕ × ℕ}
    (hw : 0 < w.2) (hv : 0 < v.2)
    (h : tripleVertices w = tripleVertices v) : w = v := by
  have hw0 : w.1 ∈ tripleVertices v := by rw [← h]; simp [tripleVertices]
  have hv0 : v.1 ∈ tripleVertices w := by rw [h]; simp [tripleVertices]
  have hw2 : w.1 + 2 * w.2 ∈ tripleVertices v := by rw [← h]; simp [tripleVertices]
  have hv2 : v.1 + 2 * v.2 ∈ tripleVertices w := by rw [h]; simp [tripleVertices]
  simp only [tripleVertices, mem_insert, mem_singleton] at hw0 hv0 hw2 hv2
  apply Prod.ext <;> omega

theorem apEdges_card (N : ℕ) (A : Finset ℕ) :
    (apEdges N A).card = (progressions N A).card := by
  apply card_image_of_injOn
  intro w hw v hv h
  exact tripleVertices_injective (by have := (mem_progressions.mp hw).2.1; omega)
    (by have := (mem_progressions.mp hv).2.1; omega) h

theorem apEdges_spec {N : ℕ} {A e : Finset ℕ} (he : e ∈ apEdges N A) :
    e ⊆ A ∧ e.card = 3 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
  obtain ⟨h0, h1, hN, hm, hl⟩ := mem_progressions.mp hw
  exact ⟨tripleVertices_subset_iff.mpr ⟨h0, hm, hl⟩,
    tripleVertices_card (by omega)⟩

theorem progressions_mono {N : ℕ} {U V : Finset ℕ} (h : U ⊆ V) :
    progressions N U ⊆ progressions N V := by
  intro w hw
  obtain ⟨h0, h1, hN, hm, hl⟩ := mem_progressions.mp hw
  exact mem_progressions.mpr ⟨h h0, h1, hN, h hm, h hl⟩

theorem apEdges_filter (N : ℕ) {A U : Finset ℕ} (h : U ⊆ A) :
    (apEdges N A).filter (fun e => e ⊆ U) = apEdges N U := by
  ext e
  constructor
  · intro he
    obtain ⟨he, heU⟩ := mem_filter.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    obtain ⟨h0, hm, hl⟩ := tripleVertices_subset_iff.mp heU
    have hw' := mem_progressions.mp hw
    exact mem_image.mpr ⟨w, mem_progressions.mpr
      ⟨h0, hw'.2.1, hw'.2.2.1, hm, hl⟩, rfl⟩
  · intro he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hw' := mem_progressions.mp hw
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w, progressions_mono h hw, rfl⟩,
      tripleVertices_subset_iff.mpr ⟨hw'.1, hw'.2.2.2.1, hw'.2.2.2.2⟩⟩

theorem triple_completion {w : ℕ × ℕ} {u v : ℕ}
    (hw : 0 < w.2) (huv : u < v)
    (hu : u ∈ tripleVertices w) (hv : v ∈ tripleVertices w) :
    ∃ z : ℕ, z ≠ u ∧ z ≠ v ∧ z ∈ tripleVertices w ∧
      tripleVertices w = {u, v, z} ∧
      (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z) := by
  simp only [tripleVertices, mem_insert, mem_singleton] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals try omega
  · refine ⟨w.1 + 2 * w.2, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · subst u v
      rfl
    · omega
  · refine ⟨w.1 + w.2, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · ext x
      simp only [tripleVertices, mem_insert, mem_singleton]
      omega
    · omega
  · refine ⟨w.1, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · ext x
      simp only [tripleVertices, mem_insert, mem_singleton]
      omega
    · omega

theorem sum_triple_sub {u v z : ℕ} (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    (∑ x ∈ ({u, v, z} : Finset ℕ), x) - u - v = z := by
  have hu : u ≠ z := Ne.symm hzu
  have hv : v ≠ z := Ne.symm hzv
  simp only [sum_insert, mem_insert, mem_singleton, huv, hu, hv,
    false_or, not_false_eq_true, sum_singleton]
  omega

end Erdos142Adjunction
