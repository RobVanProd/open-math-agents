import E11Common

namespace E11Forest

/-- A linear traversal avoids repeatedly reducing `getD` over a long table. -/
def linearEdgeWitnesses (c : ℕ) (allowed forbid core noSupplier : List ℕ)
    (tokens offset : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws =>
      vertexWitnessValid c (2 * (offset + 1) * c - 1)
        allowed forbid core noSupplier tokens w &&
      linearEdgeWitnesses c allowed forbid core noSupplier tokens (offset + 1) ws

theorem linearEdgeWitnesses_getD (c : ℕ) (allowed forbid core noSupplier : List ℕ)
    (tokens : ℕ) (ws : List (ℕ × ℕ × ℕ)) :
    ∀ offset, linearEdgeWitnesses c allowed forbid core noSupplier tokens offset ws = true →
      ∀ i, i < ws.length →
        vertexWitnessValid c (2 * (offset + i + 1) * c - 1)
          allowed forbid core noSupplier tokens (ws.getD i (0, 0, 0)) = true := by
  induction ws with
  | nil =>
    intro offset h i hi
    simp at hi
  | cons w ws ih =>
    intro offset h i hi
    simp only [linearEdgeWitnesses, Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using h.1
    | succ i =>
      have hi' : i < ws.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      have hv := ih (offset + 1) h.2 i hi'
      simpa only [List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using hv

theorem allEdgeWitnesses_of_linear (c : ℕ) (allowed forbid core noSupplier : List ℕ)
    (tokens : ℕ) (ws : List (ℕ × ℕ × ℕ))
    (h : linearEdgeWitnesses c allowed forbid core noSupplier tokens 0 ws = true) :
    allEdgeWitnesses c allowed forbid core noSupplier tokens ws = true := by
  apply List.all_eq_true.mpr
  intro i hi
  simpa only [Nat.zero_add] using
    linearEdgeWitnesses_getD c allowed forbid core noSupplier tokens ws 0 h i
      (List.mem_range.mp hi)

end E11Forest
