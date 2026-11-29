import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

namespace Erdos142Adjunction

open Finset

theorem internalEdges_apEdges_card (N : ℕ) {A U : Finset ℕ} (hU : U ⊆ A) :
    (internalEdges (apEdges N A) U).card = (progressions N U).card := by
  rw [internalEdges, apEdges_filter N hU, apEdges_card]

/-- The finite adjunction inequality from desk note 264089, including strictness
when the minimizing subset is smaller than its ambient four-term-free set. -/
theorem minimizer_adjunction (N : ℕ) (A S : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hS : S ⊆ A) (hne : S.Nonempty)
    (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (progressions N S).card) * T.card ^ 3 ≤
        (T.card + (progressions N T).card) * S.card ^ 3) :
    (3 * A.card * (progressions N S).card + 2 * A.card * S.card ≤
      S.card ^ 3 + S.card ^ 2) ∧
    (S.card < A.card →
      3 * A.card * (progressions N S).card + 2 * A.card * S.card <
        S.card ^ 3 + S.card ^ 2) := by
  have hbudget := incidence_budget (apEdges N A) A S hS
    (fun e he => apEdges_spec he)
    (fun p hp => apEdges_pair_cap N hfree hS hp)
  have hopt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (internalEdges (apEdges N A) S).card) * T.card ^ 3 ≤
        (T.card + (internalEdges (apEdges N A) T).card) * S.card ^ 3 := by
    intro T hT hnT
    rw [internalEdges_apEdges_card N hS, internalEdges_apEdges_card N hT]
    exact opt T hT hnT
  have h := generic_minimizer_adjunction (apEdges N A) A S hS hne hbudget hopt
  simpa only [internalEdges_apEdges_card N hS] using h

/-- The same theorem in the literal progression interface used by PR 51046.
No interval-flatness, sumset, asymptotic, or density hypothesis is needed. -/
theorem canonical_minimizer_adjunction (N : ℕ) (A : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    let P (U : Finset ℕ) :=
      (U ×ˢ Icc 1 N).filter (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty →
        (S.card + (P S).card) * T.card ^ 3 ≤
          (T.card + (P T).card) * S.card ^ 3) →
      (3 * A.card * (P S).card + 2 * A.card * S.card ≤ S.card ^ 3 + S.card ^ 2) ∧
      (S.card < A.card →
        3 * A.card * (P S).card + 2 * A.card * S.card < S.card ^ 3 + S.card ^ 2) := by
  dsimp only
  intro S hS hne opt
  exact minimizer_adjunction N A S hfree hS hne opt

end Erdos142Adjunction
