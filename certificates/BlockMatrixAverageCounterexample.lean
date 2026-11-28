import Mathlib

/-!
# Averaging determinants of cyclic block matrices over corner permutations

Source: Charles Cao, MathOverflow question 381970 (2021),
https://mathoverflow.net/questions/381970

This states the finite-average claim in the final edit of the source, using its
last displayed block matrix. The internal off-diagonal blocks are scalar
multiples of the identity; the upper-right block is a scalar multiple of an
arbitrary permutation matrix, and the lower-left block is its transpose.

The unspecified scalar coefficients are read as real numbers. The integer m is
at least 3, so the two corner blocks do not overlap the internal adjacent blocks;
the permutation size M satisfies 0 < M < 10, preserving the range of the source's
explicit finite-average claim. The average is uniform over all M! permutations.
No large-M limit is asserted. The linked MSE post's separate
asymptotic question is not part of this statement.

The source's original pointwise-invariance proposal is not asserted here: its
later edit already questions that proposal and advances the average claim.
-/

namespace OMA.S_mo_381970

open scoped BigOperators

noncomputable section

/-- The source's final cyclic block matrix, with zero-based block indices.
`d r` is the diagonal coefficient. `e r` is the coefficient joining block r to
block r+1 when r<m-1; `e (m-1)` is the coefficient of the two corner blocks. -/
def cyclicBlockMatrix (m M : ℕ) (d e : Fin m → ℝ)
    (σ : Equiv.Perm (Fin M)) :
    Matrix (Fin m × Fin M) (Fin m × Fin M) ℝ :=
  fun i j =>
    if i.1 = j.1 then
      d i.1 * (1 : Matrix (Fin M) (Fin M) ℝ) i.2 j.2
    else if i.1.val + 1 = j.1.val then
      e i.1 * (1 : Matrix (Fin M) (Fin M) ℝ) i.2 j.2
    else if j.1.val + 1 = i.1.val then
      e j.1 * (1 : Matrix (Fin M) (Fin M) ℝ) i.2 j.2
    else if i.1.val = 0 ∧ j.1.val + 1 = m then
      e j.1 * σ.permMatrix ℝ i.2 j.2
    else if j.1.val = 0 ∧ i.1.val + 1 = m then
      e i.1 * σ.permMatrix ℝ j.2 i.2
    else 0

/-- Uniform finite average over all choices of the corner permutation. -/
def averageDeterminant (m M : ℕ) (d e : Fin m → ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin M), (cyclicBlockMatrix m M d e σ).det) /
    (Fintype.card (Equiv.Perm (Fin M)) : ℝ)

private def identitySix : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3, 0, 1, 0, 1, 0;
     0, 3, 0, 1, 0, 1;
     1, 0, 3, 0, 1, 0;
     0, 1, 0, 3, 0, 1;
     1, 0, 1, 0, 3, 0;
     0, 1, 0, 1, 0, 3]

private def swapSix : Matrix (Fin 6) (Fin 6) ℝ :=
  !![3, 0, 1, 0, 0, 1;
     0, 3, 0, 1, 1, 0;
     1, 0, 3, 0, 1, 0;
     0, 1, 0, 3, 0, 1;
     0, 1, 1, 0, 3, 0;
     1, 0, 0, 1, 0, 3]

private theorem identitySix_matches :
    cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) 1 =
      identitySix.submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [cyclicBlockMatrix, identitySix, Matrix.submatrix, finProdFinEquiv]

private theorem swapSix_matches :
    cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) (Equiv.swap 0 1) =
      swapSix.submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [cyclicBlockMatrix, swapSix, Matrix.submatrix, finProdFinEquiv,
      Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.swap_apply_def]

theorem identity_determinant :
    (cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) 1).det = 400 := by
  rw [identitySix_matches, Matrix.det_submatrix_equiv_self]
  unfold identitySix
  eval_det

theorem swap_determinant :
    (cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) (Equiv.swap 0 1)).det = 320 := by
  rw [swapSix_matches, Matrix.det_submatrix_equiv_self]
  unfold swapSix
  eval_det

theorem average_determinant :
    averageDeterminant 3 2 (fun _ => 3) (fun _ => 1) = 360 := by
  have hperms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  unfold averageDeterminant
  rw [hperms, Finset.sum_pair hne, identity_determinant, swap_determinant, hcard]
  norm_num

/-- The same example also refutes the source's initial pointwise-invariance proposal. -/
theorem pointwise_counterexample :
    (cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) 1).det ≠
      (cyclicBlockMatrix 3 2 (fun _ => 3) (fun _ => 1) (Equiv.swap 0 1)).det := by
  rw [identity_determinant, swap_determinant]
  norm_num

/-- Complete counterexample to the finite-average assertion, at m=3 and M=2. -/
theorem main :
    ¬ (∀ (m M : ℕ), 3 ≤ m → 0 < M → M < 10 → ∀ (d e : Fin m → ℝ),
      averageDeterminant m M d e =
        (cyclicBlockMatrix m M d e 1).det) := by
  intro h
  have h2 := h 3 2 (by decide) (by decide) (by decide) (fun _ => 3) (fun _ => 1)
  rw [average_determinant, identity_determinant] at h2
  norm_num at h2

end

end OMA.S_mo_381970

#print axioms OMA.S_mo_381970.main
