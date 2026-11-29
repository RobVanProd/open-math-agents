import Mathlib

/-!
Finite incidence counting for the adjunction argument in Erdos 142.
The pair-completion observation and its use are from desk note 264089 by
thematthewdunlop-cpu. This file proves the abstract three-uniform counting
step, with no assumptions about an ordering or arithmetic progressions.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

open Finset

variable {α : Type*} [DecidableEq α]

/-- The edges of E entirely contained in S. -/
def internalEdges (E : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  E.filter (fun e => e ⊆ S)

/-- The edges made internal by adjoining y to S. -/
def newEdges (E : Finset (Finset α)) (S : Finset α) (y : α) : Finset (Finset α) :=
  internalEdges E (insert y S) \ internalEdges E S

@[simp] theorem mem_internalEdges {E : Finset (Finset α)} {S e : Finset α} :
    e ∈ internalEdges E S ↔ e ∈ E ∧ e ⊆ S := by
  simp [internalEdges]

@[simp] theorem mem_newEdges {E : Finset (Finset α)} {S e : Finset α} {y : α} :
    e ∈ newEdges E S y ↔ e ∈ E ∧ e ⊆ insert y S ∧ ¬ e ⊆ S := by
  simp only [newEdges, mem_sdiff, mem_internalEdges]
  tauto

private theorem newEdges_eq_filter (E : Finset (Finset α)) (S : Finset α) (y : α) :
    newEdges E S y = E.filter (fun e => e ⊆ insert y S ∧ ¬ e ⊆ S) := by
  ext e
  simp

private theorem pair_filter_eq (S e : Finset α) :
    (S.powersetCard 2).filter (fun p => p ⊆ e) = (e ∩ S).powersetCard 2 := by
  ext p
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

/-- One triple contributes three incidences when internal, one when it is
completed by an outside vertex, and no less than zero otherwise. -/
private theorem edge_incidence_le (A S e : Finset α) (he : e.card = 3) :
    (if e ⊆ S then 3 else 0) +
        ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card ≤
      ((S.powersetCard 2).filter (fun p => p ⊆ e)).card := by
  rw [pair_filter_eq, card_powersetCard]
  by_cases hin : e ⊆ S
  · have hi : e ∩ S = e := inter_eq_left.mpr hin
    simp [hin, hi, he]
  · obtain ⟨x, hxe, hxs⟩ := Finset.not_subset.mp hin
    have hc : ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card ≤ 1 := by
      calc
        _ ≤ ({x} : Finset α).card := card_le_card (by
          intro y hy
          have hxy : x = y := (mem_insert.mp ((mem_filter.mp hy).2.1 hxe)).resolve_right hxs
          simpa only [mem_singleton] using hxy.symm)
        _ = 1 := card_singleton x
    simp only [if_neg hin, zero_add]
    by_cases hn : ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).Nonempty
    · obtain ⟨y, hy⟩ := hn
      have hed : e \ S ⊆ {y} := by
        intro z hz
        have hz' := mem_sdiff.mp hz
        have hzy : z = y :=
          (mem_insert.mp ((mem_filter.mp hy).2.1 hz'.1)).resolve_right hz'.2
        exact mem_singleton.mpr hzy
      have hdc : (e \ S).card ≤ 1 := by
        simpa only [card_singleton] using card_le_card hed
      have hdp : 0 < (e \ S).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxe, hxs⟩⟩
      have hsum := card_sdiff_add_card_inter e S
      have hi : (e ∩ S).card = 2 := by omega
      simpa [hi] using hc
    · have hz : (A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S) = ∅ :=
        not_nonempty_iff_eq_empty.mp hn
      simp [hz]

/-- Double counting pair-edge incidences bounds the internal triples together
with all triples completed by a single vertex outside S. -/
theorem incidence_budget (E : Finset (Finset α)) (A S : Finset α)
    (_hS : S ⊆ A)
    (hE : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (hpair : ∀ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card ≤ 2) :
    3 * (internalEdges E S).card + ∑ y ∈ A \ S, (newEdges E S y).card ≤
      S.card * (S.card - 1) := by
  have hnew (y : α) : (newEdges E S y).card =
      ∑ e ∈ E, if e ⊆ insert y S ∧ ¬ e ⊆ S then 1 else 0 := by
    rw [newEdges_eq_filter, card_filter]
  have hint : 3 * (internalEdges E S).card =
      ∑ e ∈ E, if e ⊆ S then 3 else 0 := by
    rw [internalEdges, card_filter, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  have hcount :
      3 * (internalEdges E S).card + ∑ y ∈ A \ S, (newEdges E S y).card =
        ∑ e ∈ E, ((if e ⊆ S then 3 else 0) +
          ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card) := by
    rw [hint]
    simp_rw [hnew]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [card_filter]
  have hswap :
      (∑ e ∈ E, ((S.powersetCard 2).filter (fun p => p ⊆ e)).card) =
        ∑ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card := by
    simp_rw [card_filter]
    exact sum_comm
  calc
    _ = ∑ e ∈ E, ((if e ⊆ S then 3 else 0) +
          ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card) := hcount
    _ ≤ ∑ e ∈ E, ((S.powersetCard 2).filter (fun p => p ⊆ e)).card :=
      sum_le_sum (fun e he => edge_incidence_le A S e (hE e he).2)
    _ = ∑ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card := hswap
    _ ≤ ∑ _p ∈ S.powersetCard 2, 2 := sum_le_sum hpair
    _ = S.card.choose 2 * 2 := by simp
    _ ≤ S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_le_self _ _

end Erdos142Adjunction
