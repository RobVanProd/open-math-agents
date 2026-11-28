import OMAStatements.S_mo_381970

/-!
Counterexample to Charles Cao's finite-average conjecture, MO 381970.
Source: https://mathoverflow.net/questions/381970
Take three blocks of size two, with diagonal coefficients 3 and all edge
coefficients 1. The identity and swap corner permutations have determinants
400 and 320, so their uniform average is 360, not the identity value 400.
-/

namespace OMA.MO381970Counterexample

open OMA.S_mo_381970
open scoped BigOperators

noncomputable section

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

end

end OMA.MO381970Counterexample

open OMA.MO381970Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381970.main) := by
  intro h
  have h2 := h 3 2 (by decide) (by decide) (by decide) (fun _ => 3) (fun _ => 1)
  rw [average_determinant, identity_determinant] at h2
  norm_num at h2
