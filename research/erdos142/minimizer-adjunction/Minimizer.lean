import Mathlib

/-!
Generic finite minimizer assembly for the adjunction argument in Erdos 142.
This source part follows Arithmetic.lean and Incidence.lean in the full harness.
The ordinary argument is due to thematthewdunlop-cpu, desk note 264089.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

open Finset

variable {α : Type*} [DecidableEq α]

/-- Adjoining a vertex splits the internal edges into old edges and new edges. -/
theorem card_internalEdges_insert (E : Finset (Finset α)) (S : Finset α) (y : α) :
    (internalEdges E (insert y S)).card =
      (internalEdges E S).card + (newEdges E S y).card := by
  have hsub : internalEdges E S ⊆ internalEdges E (insert y S) := by
    intro e he
    obtain ⟨heE, heS⟩ := mem_internalEdges.mp he
    exact mem_internalEdges.mpr ⟨heE, heS.trans (subset_insert y S)⟩
  have hcount := card_sdiff_add_card_eq_card hsub
  change (newEdges E S y).card + (internalEdges E S).card =
    (internalEdges E (insert y S)).card at hcount
  omega

/-- An insertion-minimizing nonempty set satisfies the adjunction bound whenever
the pair-incidence budget is available. The bound is strict for a larger ambient
set. No assumptions on edge cardinalities or pair multiplicities are needed here;
those belong to the separate proof of the supplied budget. -/
theorem generic_minimizer_adjunction
    (E : Finset (Finset α)) (A S : Finset α)
    (hS : S ⊆ A) (hne : S.Nonempty)
    (hbudget : 3 * (internalEdges E S).card +
        ∑ y ∈ A \ S, (newEdges E S y).card ≤ S.card * (S.card - 1))
    (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (internalEdges E S).card) * T.card ^ 3 ≤
        (T.card + (internalEdges E T).card) * S.card ^ 3) :
    (3 * A.card * (internalEdges E S).card + 2 * A.card * S.card ≤
      S.card ^ 3 + S.card ^ 2) ∧
    (S.card < A.card →
      3 * A.card * (internalEdges E S).card + 2 * A.card * S.card <
        S.card ^ 3 + S.card ^ 2) := by
  classical
  have hs : 0 < S.card := card_pos.mpr hne
  have hsa : S.card ≤ A.card := card_le_card hS
  have hcard : (A \ S).card = A.card - S.card := card_sdiff_of_subset hS
  have hlocal (y : α) (hy : y ∈ A \ S) :
      2 * S.card + 3 * (internalEdges E S).card <
        S.card * (newEdges E S y).card := by
    obtain ⟨hyA, hyS⟩ := mem_sdiff.mp hy
    have hins : insert y S ⊆ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hyA
      · exact hS hz
    have hopt := opt (insert y S) hins (insert_nonempty y S)
    rw [card_insert_of_notMem hyS, card_internalEdges_insert E S y] at hopt
    exact insertion_degree_bound S.card (internalEdges E S).card
      (newEdges E S y).card hs (by simpa only [Nat.add_assoc] using hopt)
  have haggregate :
      (A.card - S.card) * (2 * S.card + 3 * (internalEdges E S).card) ≤
        S.card * (∑ y ∈ A \ S, (newEdges E S y).card) := by
    calc
      _ = ∑ _y ∈ A \ S, (2 * S.card + 3 * (internalEdges E S).card) := by
        simp [hcard]
      _ ≤ ∑ y ∈ A \ S, S.card * (newEdges E S y).card :=
        sum_le_sum (fun y hy => (hlocal y hy).le)
      _ = _ := by rw [mul_sum]
  have hstrict : S.card < A.card →
      (A.card - S.card) * (2 * S.card + 3 * (internalEdges E S).card) <
        S.card * (∑ y ∈ A \ S, (newEdges E S y).card) := by
    intro hproper
    have houtside : (A \ S).Nonempty := sdiff_nonempty_of_card_lt_card hproper
    calc
      _ = ∑ _y ∈ A \ S, (2 * S.card + 3 * (internalEdges E S).card) := by
        simp [hcard]
      _ < ∑ y ∈ A \ S, S.card * (newEdges E S y).card :=
        sum_lt_sum_of_nonempty houtside hlocal
      _ = _ := by rw [mul_sum]
  exact adjunction_bound_and_strict A.card S.card (internalEdges E S).card
    (∑ y ∈ A \ S, (newEdges E S y).card) hs hsa hbudget haggregate hstrict

end Erdos142Adjunction
