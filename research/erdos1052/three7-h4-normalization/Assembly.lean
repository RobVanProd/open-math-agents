namespace OMA.RobThreeSeven

open scoped BigOperators

/-- The exact H4 balance realizes the two possible residual three-adic allocations.
The source exclusions and lower bound on a in H4 are not needed for this helper. -/
theorem normalized_residual {a : ℕ} {P : Finset ℕ}
    (ha : a % 16 = 8)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hsix : ({11, 23, 43, 137, 257, 547} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) :
    let R := P \ forcedCore
    ((2 ^ a + 1) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 150345 * (∏ p ∈ R, p)) ∧
    (((2 ^ a + 1) / 257) * 2 ^ 18 * (∏ p ∈ R, (p + 1)) =
      2 ^ (a + 1) * 585 * (∏ p ∈ R, p)) ∧
    (∑ p ∈ R, (p + 1).factorization 3 = 2) ∧
    ((∃ p ∈ R, (p + 1).factorization 3 = 2 ∧
        ∀ q ∈ R, q ≠ p → (q + 1).factorization 3 = 0) ∨
      (∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧
        (p + 1).factorization 3 = 1 ∧ (q + 1).factorization 3 = 1 ∧
        ∀ r ∈ R, r ≠ p → r ≠ q → (r + 1).factorization 3 = 0)) := by
  dsimp only
  have hC := forcedCore_subset hsix h5 h7 h13
  have hbal := normalized_balance hC E
  have heven : Even a := ⟨a / 2, by omega⟩
  have hR : ∀ p ∈ P \ forcedCore, p.Prime ∧ p ≠ 3 := by
    intro p hp
    have h := hP p (Finset.mem_sdiff.mp hp).1
    exact ⟨h.1, h.2.2⟩
  have hsum := residual_three_ledger heven hR hbal
  exact ⟨hbal, normalized_quotient_balance ha hC E, hsum, sum_eq_two_cases hsum⟩

end OMA.RobThreeSeven
