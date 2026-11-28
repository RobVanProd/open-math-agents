import Mathlib

/-!
# Determinants of the skew Toeplitz matrices in OEIS A331491

Source: https://oeis.org/A331491
Stefano Spezia, 18 January 2020; source text CC BY-SA 4.0.
Formalization: @RobVanProd, assisted by OpenAI Codex (GPT-6 Astra Pro).

Checked with Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474.
The final theorem uses only propext, Classical.choice, and Quot.sound.
The exact source matrix is used below, including the empty-matrix case.
-/

namespace OMA.S_oeis_a331491

open Matrix

def toeplitz (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => if i < j then (((j.val - i.val + 1) / 2 : ℕ) : ℤ)
    else -(((i.val - j.val + 1) / 2 : ℕ) : ℤ)

/-- A zero lower-right skew block reduces the determinant to a square. -/
private theorem det_skew_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L C : Matrix ι ι ℤ) :
    (fromBlocks L C (-C.transpose) 0).det = C.det ^ 2 := by
  let E : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  let F : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 0 1 1
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 0 (-1) 1 0
  have hE : E.det = 1 := by simp [E]
  have hF : F.det = 1 := by simp [F]
  have hJfactor : J = E * F * E := by
    simp [J, E, F, fromBlocks_multiply]
  have hJ : J.det = 1 := by rw [hJfactor, det_mul, det_mul, hE, hF]; ring
  have hprod : fromBlocks L C (-C.transpose) 0 * J =
      fromBlocks C (-L) 0 C.transpose := by
    simp [J, fromBlocks_multiply]
  have hd := congrArg Matrix.det hprod
  rw [det_mul, hJ, mul_one, det_fromBlocks_zero₂₁, det_transpose] at hd
  simpa only [pow_two] using hd

private def lin (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (j.val : ℤ) - i.val

private def upper (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if i ≤ j then 1 else 0

private def core (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (j.val : ℤ) + 1 + if i ≤ j then 1 else 0

/-- The row-difference operator is `1 - shift m`; its determinant is one. -/
private def shift (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if j.val = i.val + 1 then 1 else 0

private theorem det_one_sub_shift (m : ℕ) :
    (1 - shift m).det = 1 := by
  have hu : (1 - shift m).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have hij : i ≠ j := ne_of_gt hji
    have hsucc : ¬j.val = i.val + 1 := by omega
    simp [Matrix.sub_apply, shift, hij, hsucc]
  rw [Matrix.det_of_isUpperTriangular hu]
  simp [Matrix.sub_apply, shift]

private theorem diff_core_apply (m : ℕ) (i j : Fin m) :
    ((1 - shift m) * core m) i j =
      if hi : i.val + 1 < m then core m i j - core m ⟨i.val + 1, hi⟩ j
      else core m i j := by
  classical
  rw [Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.sub_apply]
  by_cases hi : i.val + 1 < m
  · let t : Fin m := ⟨i.val + 1, hi⟩
    have ht (k : Fin m) : k.val = i.val + 1 ↔ k = t := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; subst k; rfl
    simp [hi, Matrix.mul_apply, shift, ht, t]
  · have ht (k : Fin m) : ¬k.val = i.val + 1 := by omega
    simp [hi, Matrix.mul_apply, shift, ht]

private theorem det_core (m : ℕ) : (core m).det = (m : ℤ) + 1 := by
  cases m with
  | zero => simp
  | succ k =>
    let D := (1 - shift (k + 1)) * core (k + 1)
    have hlow : D.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      have hi : i.val + 1 < k + 1 := by omega
      have hle : i ≤ j := le_of_lt hij'
      have hle' : (⟨i.val + 1, hi⟩ : Fin (k + 1)) ≤ j := by
        simp only [Fin.le_iff_val_le_val]; omega
      simp [D, diff_core_apply, hi, core, hle, hle']
    have hdiag (i : Fin (k + 1)) : D i i =
        if i = Fin.last k then (k : ℤ) + 2 else 1 := by
      by_cases hlast : i = Fin.last k
      · subst i
        simp [D, diff_core_apply, core]
        ring
      · have hi : i.val + 1 < k + 1 := by
          have : i.val ≠ k := by intro h; exact hlast (Fin.ext h)
          omega
        have hnot : ¬ (⟨i.val + 1, hi⟩ : Fin (k + 1)) ≤ i := by
          simp only [Fin.le_iff_val_le_val]; omega
        simp [D, diff_core_apply, hi, core, hnot, hlast]
    have hdetD : D.det = (k : ℤ) + 2 := by
      rw [Matrix.det_of_isLowerTriangular D hlow]
      simp only [hdiag]
      rw [Fin.prod_univ_castSucc]
      simp
    have hmul : D.det = (core (k + 1)).det := by
      change ((1 - shift (k + 1)) * core (k + 1)).det = (core (k + 1)).det
      rw [det_mul, det_one_sub_shift, one_mul]
    rw [← hmul, hdetD]
    push_cast
    ring

/-- The first two original indices provide an invertible integer pivot. -/
private def pivot : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

private instance pivotInvertible : Invertible pivot where
  invOf := !![0, -1; 1, 0]
  invOf_mul_self := by decide
  mul_invOf_self := by decide

private theorem det_pivot : pivot.det = 1 := by
  norm_num [pivot, Matrix.det_fin_two]

private def topRight (m : ℕ) : Matrix (Fin 2) (Fin m ⊕ Fin m) ℤ :=
  fun i j => match j with
    | .inl r => (r.val : ℤ) + 1
    | .inr r => (r.val : ℤ) + 1 + if i = 0 then 1 else 0

private def lowerRight (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
  fromBlocks (lin m) (lin m + upper m) (lin m - (upper m).transpose) (lin m)

private def fullBlock (m : ℕ) :
    Matrix (Fin 2 ⊕ (Fin m ⊕ Fin m)) (Fin 2 ⊕ (Fin m ⊕ Fin m)) ℤ :=
  fromBlocks pivot (topRight m) (-(topRight m).transpose) (lowerRight m)

/-- Eliminating the pivot leaves the block matrix `[[L,C],[-Cᵀ,0]]`. -/
private theorem schur_eq (m : ℕ) :
    lowerRight m - (-(topRight m).transpose) * ⅟pivot * topRight m =
      fromBlocks (lin m) (core m) (-(core m).transpose) 0 := by
  have hinv : ⅟pivot = !![0, -1; 1, 0] := rfl
  rw [hinv]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp [lowerRight, topRight, lin, upper, core, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.transpose_apply]; (try split_ifs) <;> ring

private theorem det_fullBlock (m : ℕ) : (fullBlock m).det = ((m : ℤ) + 1) ^ 2 := by
  rw [fullBlock, det_fromBlocks₁₁, det_pivot, one_mul, schur_eq,
    det_skew_block, det_core]

/-- Keep indices 0 and 1 first, then the remaining even indices, then the odd indices. -/
private def indexMap (m : ℕ) : Fin 2 ⊕ (Fin m ⊕ Fin m) → Fin (2 * (m + 1))
  | .inl i => ⟨i.val, by omega⟩
  | .inr (.inl i) => ⟨2 * (i.val + 1), by omega⟩
  | .inr (.inr i) => ⟨2 * (i.val + 1) + 1, by omega⟩

private theorem indexMap_injective (m : ℕ) : Function.Injective (indexMap m) := by
  rintro (a | a | a) (b | b | b) h
  all_goals have hv := congrArg Fin.val h
  all_goals simp only [indexMap] at hv
  · have hab : a = b := Fin.ext hv
    subst b; rfl
  · omega
  · omega
  · omega
  · have hab : a = b := Fin.ext (by omega)
    subst b; rfl
  · omega
  · omega
  · omega
  · have hab : a = b := Fin.ext (by omega)
    subst b; rfl

private noncomputable def indexEquiv (m : ℕ) :
    Fin 2 ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * (m + 1)) :=
  Equiv.ofBijective (indexMap m)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨indexMap_injective m, by simp; omega⟩)

private theorem reindex_eq (m : ℕ) :
    (toeplitz (2 * (m + 1))).submatrix (indexEquiv m) (indexEquiv m) = fullBlock m := by
  ext a b
  change toeplitz _ (indexMap m a) (indexMap m b) = fullBlock m a b
  rcases a with a | a | a <;> rcases b with b | b | b
  all_goals
    simp only [toeplitz, indexMap, Fin.lt_def, Fin.le_iff_val_le_val,
      Fin.val_mk, fullBlock, lowerRight, lin, upper, topRight,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply]
  · fin_cases a <;> fin_cases b <;> norm_num [pivot]
  · split_ifs <;> omega
  · fin_cases a <;> norm_num <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega
  · fin_cases b <;> norm_num <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

private theorem determinant_positive (n : ℕ) (hn : 0 < n) :
    (toeplitz (2 * n)).det = (n : ℤ) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg Matrix.det (reindex_eq m)
  rw [det_submatrix_equiv_self, det_fullBlock] at h
  simpa using h

/-- The complete determinant conjecture from OEIS A331491, including dimension zero. -/
theorem certificate :
    (toeplitz 0).det = 1 ∧
      ∀ n : ℕ, 0 < n → (toeplitz (2 * n)).det = (n : ℤ) ^ 2 := by
  exact ⟨by simp, determinant_positive⟩

#print axioms certificate

end OMA.S_oeis_a331491
