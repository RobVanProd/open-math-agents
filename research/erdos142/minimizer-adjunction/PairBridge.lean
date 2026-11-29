import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

namespace Erdos142Adjunction

open Finset

theorem apEdges_pair_cap_ordered (N : ℕ) {A : Finset ℕ} {u v : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    ((apEdges N A).filter (fun e => ({u, v} : Finset ℕ) ⊆ e)).card ≤ 2 := by
  classical
  let F := (apEdges N A).filter (fun e => ({u, v} : Finset ℕ) ⊆ e)
  let C := A.filter (fun z => z ≠ u ∧ z ≠ v ∧
    (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z))
  let third := fun e : Finset ℕ => (∑ x ∈ e, x) - u - v
  have identify (e : Finset ℕ) (he : e ∈ F) :
      ∃ z ∈ C, e = {u, v, z} ∧ third e = z := by
    obtain ⟨heA, hpair⟩ := mem_filter.mp he
    have heSub := (apEdges_spec heA).1
    obtain ⟨w, hw, rfl⟩ := mem_image.mp heA
    obtain ⟨z, hzu, hzv, hz, heq, hrel⟩ := triple_completion
      (by have := (mem_progressions.mp hw).2.1; omega) huv
      (hpair (by simp)) (hpair (by simp))
    refine ⟨z, mem_filter.mpr ⟨heSub hz, hzu, hzv, hrel⟩, heq, ?_⟩
    dsimp [third]
    rw [heq]
    exact sum_triple_sub (by omega) hzu hzv
  have hcard : F.card ≤ C.card := by
    apply card_le_card_of_injOn third
    · intro e he
      obtain ⟨z, hz, _, hez⟩ := identify e he
      change third e ∈ C
      rw [hez]
      exact hz
    · intro e he f hf h
      obtain ⟨z, _, hez, htz⟩ := identify e he
      obtain ⟨w, _, hfw, htw⟩ := identify f hf
      have hzw : z = w := by rw [← htz, ← htw]; exact h
      rw [hez, hfw, hzw]
  exact hcard.trans (pair_completion_card_le_two hfree hu hv huv)

theorem apEdges_pair_cap (N : ℕ) {A S p : Finset ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hS : S ⊆ A)
    (hp : p ∈ S.powersetCard 2) :
    ((apEdges N A).filter (fun e => p ⊆ e)).card ≤ 2 := by
  obtain ⟨hpS, hpcard⟩ := mem_powersetCard.mp hp
  obtain ⟨u, v, huv, hp⟩ := card_eq_two.mp hpcard
  have hu : u ∈ A := hS (hpS (by rw [hp]; simp))
  have hv : v ∈ A := hS (hpS (by rw [hp]; simp))
  rcases Nat.lt_or_gt_of_ne huv with huv | hvu
  · rw [hp]
    exact apEdges_pair_cap_ordered N hfree hu hv huv
  · have hp' : p = {v, u} := by rw [hp]; exact pair_comm u v
    rw [hp']
    exact apEdges_pair_cap_ordered N hfree hv hu hvu

end Erdos142Adjunction
