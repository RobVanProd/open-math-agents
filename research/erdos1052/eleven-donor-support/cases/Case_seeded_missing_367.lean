import E11Common

/-! Concrete sparse potential certificate for seeded_missing_367.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_seeded_missing_367

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 83, 331, 367, 661]
def core : List ℕ := [5, 11, 23, 29, 31, 43, 47, 61, 71, 127, 283]
def noSupplier : List ℕ := []
def spent : ℕ := 7
def tokens : ℕ := 0
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(19, (6, 5, 29)), (37, (3, 19, 0)), (53, (7, 1, 0)), (59, (6, 5, 29)), (73, (3, 37, 0)), (79, (6, 5, 29)), (157, (3, 79, 0)), (211, (3, 53, 0))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (124 / 125 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 53 then 1 else
  if p = 5 then (2391164943 / 1953125000 : ℚ) else
  if p = 11 then (594887427 / 537109375 : ℚ) else
  if p = 23 then (51792743 / 50000000 : ℚ) else
  if p = 29 then (25711451 / 25000000 : ℚ) else
  if p = 31 then (101861123 / 96875000 : ℚ) else
  if p = 43 then (6396639 / 6250000 : ℚ) else
  if p = 47 then (50732229 / 50000000 : ℚ) else
  if p = 61 then (101861123 / 100000000 : ℚ) else
  if p = 71 then (433986771618 / 433349609375 : ℚ) else
  if p = 127 then (50395103 / 50000000 : ℚ) else
  if p = 283 then (25088841 / 25000000 : ℚ) else
  if p = 463 then (20043873 / 20000000 : ℚ) else
  if p = 487 then (100218201 / 100000000 : ℚ) else
  if p = 751 then (100151829 / 100000000 : ℚ) else
  if p = 1471 then (100069983 / 100000000 : ℚ) else
  if p = 2161 then (100049169 / 100000000 : ℚ) else
  if p = 5503 then (100020173 / 100000000 : ℚ) else
  if p = 6007 then (12502331 / 12500000 : ℚ) else
  default_potential rho p

theorem hv_5 : (5 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_5 : beta 5 = (2391164943 / 1953125000 : ℚ) := by
  norm_num [beta]

theorem wv_5 : weighted_factor rho 5 = (744 / 625 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5]
  norm_num

theorem hv_11 : (11 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 4) (by norm_num) (by norm_num)

theorem bv_11 : beta 11 = (594887427 / 537109375 : ℚ) := by
  norm_num [beta]

theorem wv_11 : weighted_factor rho 11 = (1488 / 1375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_11]
  norm_num

theorem hv_23 : (23 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_23 : beta 23 = (51792743 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_23 : weighted_factor rho 23 = (2976 / 2875 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_23]
  norm_num

theorem hv_29 : (29 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 10) (by norm_num) (by norm_num)

theorem bv_29 : beta 29 = (25711451 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_29 : weighted_factor rho 29 = (744 / 725 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_29]
  norm_num

theorem hv_31 : (31 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 32) (by norm_num) (by norm_num)

theorem bv_31 : beta 31 = (101861123 / 96875000 : ℚ) := by
  norm_num [beta]

theorem wv_31 : weighted_factor rho 31 = (32 / 31 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_31]
  norm_num

theorem hv_43 : (43 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 44) (by norm_num) (by norm_num)

theorem bv_43 : beta 43 = (6396639 / 6250000 : ℚ) := by
  norm_num [beta]

theorem wv_43 : weighted_factor rho 43 = (44 / 43 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_43]
  norm_num

theorem hv_47 : (47 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16) (by norm_num) (by norm_num)

theorem bv_47 : beta 47 = (50732229 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_47 : weighted_factor rho 47 = (5952 / 5875 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_47]
  norm_num

theorem hv_53 : (53 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_53 : beta 53 = (1 / 1 : ℚ) := by
  norm_num [beta]

theorem hv_61 : (61 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 62) (by norm_num) (by norm_num)

theorem bv_61 : beta 61 = (101861123 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_61 : weighted_factor rho 61 = (62 / 61 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_61]
  norm_num

theorem hv_71 : (71 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_71 : beta 71 = (433986771618 / 433349609375 : ℚ) := by
  norm_num [beta]

theorem wv_71 : weighted_factor rho 71 = (1107072 / 1109375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_71]
  norm_num

theorem hv_127 : (127 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 128) (by norm_num) (by norm_num)

theorem bv_127 : beta 127 = (50395103 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_127 : weighted_factor rho 127 = (128 / 127 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_127]
  norm_num

theorem hv_283 : (283 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 284) (by norm_num) (by norm_num)

theorem bv_283 : beta 283 = (25088841 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_283 : weighted_factor rho 283 = (284 / 283 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_283]
  norm_num

theorem hv_463 : (463 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 464) (by norm_num) (by norm_num)

theorem bv_463 : beta 463 = (20043873 / 20000000 : ℚ) := by
  norm_num [beta]

theorem wv_463 : weighted_factor rho 463 = (464 / 463 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_463]
  norm_num

theorem hv_487 : (487 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 488) (by norm_num) (by norm_num)

theorem bv_487 : beta 487 = (100218201 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_487 : weighted_factor rho 487 = (488 / 487 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_487]
  norm_num

theorem hv_751 : (751 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 752) (by norm_num) (by norm_num)

theorem bv_751 : beta 751 = (100151829 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_751 : weighted_factor rho 751 = (752 / 751 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_751]
  norm_num

theorem hv_1471 : (1471 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 1472) (by norm_num) (by norm_num)

theorem bv_1471 : beta 1471 = (100069983 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_1471 : weighted_factor rho 1471 = (1472 / 1471 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_1471]
  norm_num

theorem hv_2161 : (2161 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 2162) (by norm_num) (by norm_num)

theorem bv_2161 : beta 2161 = (100049169 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_2161 : weighted_factor rho 2161 = (2162 / 2161 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_2161]
  norm_num

theorem hv_5503 : (5503 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 5504) (by norm_num) (by norm_num)

theorem bv_5503 : beta 5503 = (100020173 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_5503 : weighted_factor rho 5503 = (5504 / 5503 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5503]
  norm_num

theorem hv_6007 : (6007 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 6008) (by norm_num) (by norm_num)

theorem bv_6007 : beta 6007 = (12502331 / 12500000 : ℚ) := by
  norm_num [beta]

theorem wv_6007 : weighted_factor rho 6007 = (6008 / 6007 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_6007]
  norm_num

theorem hv_8191 : (8191 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 8192) (by norm_num) (by norm_num)

theorem bv_8191 : beta 8191 = (4096 / 4095 : ℚ) := by
  change default_potential rho 8191 = (4096 / 4095 : ℚ)
  unfold default_potential rho
  rw [hv_8191]
  norm_num

theorem bounds {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, weighted_factor rho p ≤ beta p ∧
      beta p ≤ default_potential rho p := by
  intro p hp
  by_cases h_53 : p = 53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_5 : p = 5
  · subst p
    rw [wv_5, bv_5]
    unfold default_potential rho
    rw [hv_5]
    norm_num
  by_cases h_11 : p = 11
  · subst p
    rw [wv_11, bv_11]
    unfold default_potential rho
    rw [hv_11]
    norm_num
  by_cases h_23 : p = 23
  · subst p
    rw [wv_23, bv_23]
    unfold default_potential rho
    rw [hv_23]
    norm_num
  by_cases h_29 : p = 29
  · subst p
    rw [wv_29, bv_29]
    unfold default_potential rho
    rw [hv_29]
    norm_num
  by_cases h_31 : p = 31
  · subst p
    rw [wv_31, bv_31]
    unfold default_potential rho
    rw [hv_31]
    norm_num
  by_cases h_43 : p = 43
  · subst p
    rw [wv_43, bv_43]
    unfold default_potential rho
    rw [hv_43]
    norm_num
  by_cases h_47 : p = 47
  · subst p
    rw [wv_47, bv_47]
    unfold default_potential rho
    rw [hv_47]
    norm_num
  by_cases h_61 : p = 61
  · subst p
    rw [wv_61, bv_61]
    unfold default_potential rho
    rw [hv_61]
    norm_num
  by_cases h_71 : p = 71
  · subst p
    rw [wv_71, bv_71]
    unfold default_potential rho
    rw [hv_71]
    norm_num
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
    norm_num
  by_cases h_283 : p = 283
  · subst p
    rw [wv_283, bv_283]
    unfold default_potential rho
    rw [hv_283]
    norm_num
  by_cases h_463 : p = 463
  · subst p
    rw [wv_463, bv_463]
    unfold default_potential rho
    rw [hv_463]
    norm_num
  by_cases h_487 : p = 487
  · subst p
    rw [wv_487, bv_487]
    unfold default_potential rho
    rw [hv_487]
    norm_num
  by_cases h_751 : p = 751
  · subst p
    rw [wv_751, bv_751]
    unfold default_potential rho
    rw [hv_751]
    norm_num
  by_cases h_1471 : p = 1471
  · subst p
    rw [wv_1471, bv_1471]
    unfold default_potential rho
    rw [hv_1471]
    norm_num
  by_cases h_2161 : p = 2161
  · subst p
    rw [wv_2161, bv_2161]
    unfold default_potential rho
    rw [hv_2161]
    norm_num
  by_cases h_5503 : p = 5503
  · subst p
    rw [wv_5503, bv_5503]
    unfold default_potential rho
    rw [hv_5503]
    norm_num
  by_cases h_6007 : p = 6007
  · subst p
    rw [wv_6007, bv_6007]
    unfold default_potential rho
    rw [hv_6007]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_53, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_283, if_neg h_463, if_neg h_487, if_neg h_751, if_neg h_1471, if_neg h_2161, if_neg h_5503, if_neg h_6007]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩

def edge_23 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 7, 0), (7, 1, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (2, 367, 0),
  (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 19, 0), (1, 3, 0), (4, 7, 0), (1, 13, 0), (1, 3, 0),
  (1, 11, 0), (7, 1, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0), (7, 1, 0),
  (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (1, 31, 0), (1, 7, 0), (1, 3, 0), (0, 1471, 0),
  (1, 37, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (4, 19, 0), (1, 11, 0), (1, 3, 0),
  (1, 5, 0), (4, 7, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0), (0, 2161, 0), (7, 1, 0),
  (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0), (3, 53, 0), (1, 13, 0), (1, 3, 0), (1, 5, 0),
  (4, 19, 0), (1, 3, 0), (3, 59, 0), (1, 31, 0), (1, 3, 0), (6, 31, 61)
]

set_option maxRecDepth 4096 in
theorem edge_23_length : edge_23.length = 62 := by rfl

set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [1471, 2161] forbid core noSupplier tokens edge_23 = true := by
  apply allEdgeWitnesses_of_linear 23 [1471, 2161] forbid core noSupplier tokens edge_23
  decide

def edge_29 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 5, 0), (7, 1, 0), (1, 3, 0), (1, 17, 0), (7, 1, 0), (1, 3, 0), (0, 463, 0),
  (7, 1, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 11, 0)
]

set_option maxRecDepth 4096 in
theorem edge_29_length : edge_29.length = 15 := by rfl

set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [463] forbid core noSupplier tokens edge_29 = true := by
  apply allEdgeWitnesses_of_linear 29 [463] forbid core noSupplier tokens edge_29
  decide

def edge_43 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (7, 1, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (7, 1, 0), (4, 5, 0), (1, 3, 0), (7, 1, 0), (4, 13, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 23, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0), (7, 1, 0),
  (1, 7, 0), (1, 3, 0), (1, 11, 0), (1, 29, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (4, 11, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0), (4, 37, 0), (1, 3, 0), (1, 7, 0), (1, 19, 0),
  (1, 3, 0), (1, 23, 0), (5, 43, 0), (1, 3, 0), (1, 53, 0), (1, 5, 0), (1, 3, 0), (7, 1, 0),
  (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (7, 1, 0), (4, 5, 0), (1, 3, 0),
  (1, 13, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (0, 5503, 0),
  (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 17, 0), (1, 13, 0), (1, 3, 0), (1, 41, 0),
  (3, 73, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 19, 0), (3, 79, 0), (1, 3, 0),
  (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 31, 0), (4, 5, 0), (1, 3, 0), (4, 29, 0), (1, 7, 0),
  (1, 3, 0), (1, 71, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 59, 0), (1, 3, 0), (1, 5, 0),
  (1, 19, 0), (1, 3, 0), (4, 11, 0), (4, 5, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0),
  (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 37, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0),
  (1, 3, 0), (4, 19, 0), (1, 11, 0)
]

set_option maxRecDepth 4096 in
theorem edge_43_length : edge_43.length = 115 := by rfl

set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [5503] forbid core noSupplier tokens edge_43 = true := by
  apply allEdgeWitnesses_of_linear 43 [5503] forbid core noSupplier tokens edge_43
  decide

def edge_47 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 11, 0), (7, 1, 0), (1, 3, 0), (1, 7, 0), (7, 1, 0), (1, 3, 0), (0, 751, 0),
  (1, 5, 0), (1, 3, 0), (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_47_length : edge_47.length = 14 := by rfl

set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [751] forbid core noSupplier tokens edge_47 = true := by
  apply allEdgeWitnesses_of_linear 47 [751] forbid core noSupplier tokens edge_47
  decide

def edge_61 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 0), (1, 3, 0), (1, 5, 0), (0, 487, 0), (1, 3, 0), (1, 17, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_61_length : edge_61.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61 = true := by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide

def edge_127 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 0), (1, 3, 0), (7, 1, 0), (1, 5, 0), (1, 3, 0), (7, 1, 0), (4, 7, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 11, 0), (4, 13, 0), (1, 3, 0), (1, 13, 0), (1, 17, 0),
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (7, 1, 0), (1, 13, 0), (1, 3, 0), (1, 19, 0), (4, 31, 0), (1, 3, 0),
  (1, 17, 0), (1, 5, 0), (1, 3, 0), (1, 41, 0), (4, 37, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (4, 7, 0), (1, 67, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 73, 0),
  (1, 5, 0), (1, 3, 0), (4, 17, 0), (1, 47, 0), (1, 3, 0), (1, 5, 0), (1, 61, 0), (1, 3, 0),
  (1, 31, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (4, 61, 0), (1, 3, 0), (4, 7, 0), (1, 5, 0),
  (1, 3, 0), (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 23, 0), (1, 3, 0), (7, 1, 0),
  (4, 73, 0), (1, 3, 0), (1, 43, 0), (1, 97, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (1, 59, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 19, 0), (1, 7, 0),
  (1, 3, 0), (4, 5, 0), (1, 29, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (1, 37, 0),
  (1, 71, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 103, 0), (1, 3, 0),
  (4, 5, 0), (1, 13, 0), (1, 3, 0), (7, 1, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (4, 7, 0),
  (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (4, 13, 0), (1, 17, 0), (1, 3, 0), (1, 29, 0),
  (1, 73, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (5, 127, 0), (1, 3, 0),
  (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 13, 0), (1, 11, 0), (1, 3, 0), (1, 17, 0), (4, 17, 0),
  (1, 3, 0), (4, 23, 0), (1, 5, 0), (1, 3, 0), (1, 59, 0), (4, 71, 0), (1, 3, 0), (1, 5, 0),
  (1, 13, 0), (1, 3, 0), (4, 7, 0), (4, 37, 0), (1, 3, 0), (1, 31, 0), (1, 7, 0), (1, 3, 0),
  (4, 17, 0), (1, 5, 0), (1, 3, 0), (4, 13, 0), (3, 157, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (1, 23, 0), (1, 19, 0), (1, 3, 0), (1, 7, 0), (1, 11, 0), (1, 3, 0), (1, 71, 0),
  (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0),
  (1, 11, 0), (1, 29, 0), (1, 3, 0), (1, 131, 0), (1, 31, 0), (1, 3, 0), (1, 53, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (4, 11, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (7, 1, 0),
  (1, 7, 0), (1, 3, 0), (4, 5, 0), (4, 7, 0), (1, 3, 0), (4, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 19, 0), (4, 101, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 7, 0), (1, 23, 0),
  (1, 3, 0), (1, 11, 0), (3, 211, 0), (1, 3, 0), (4, 71, 0), (1, 5, 0), (1, 3, 0), (1, 83, 0),
  (4, 7, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (1, 113, 0), (1, 13, 0), (1, 3, 0),
  (4, 5, 0), (1, 137, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 23, 0), (1, 11, 0),
  (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 17, 0), (1, 61, 0), (1, 3, 0), (1, 47, 0),
  (1, 41, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0), (4, 41, 0), (1, 43, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (4, 7, 0), (1, 179, 0), (1, 3, 0), (1, 239, 0), (1, 7, 0),
  (1, 3, 0), (1, 19, 0), (1, 5, 0), (1, 3, 0), (4, 29, 0), (1, 13, 0), (1, 3, 0), (1, 5, 0),
  (1, 11, 0), (1, 3, 0), (1, 73, 0), (4, 67, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0),
  (4, 7, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (1, 41, 0)
]

set_option maxRecDepth 4096 in
theorem edge_127_length : edge_127.length = 282 := by rfl

set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [] forbid core noSupplier tokens edge_127 = true := by
  apply allEdgeWitnesses_of_linear 127 [] forbid core noSupplier tokens edge_127
  decide

def edge_283 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (7, 1, 0), (1, 31, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0),
  (1, 11, 0), (4, 5, 0), (1, 3, 0), (7, 1, 0), (1, 7, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0),
  (1, 3, 0), (1, 61, 0), (4, 19, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 17, 0),
  (4, 5, 0), (1, 3, 0), (1, 7, 0), (1, 13, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (1, 19, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 43, 0), (1, 3, 0), (4, 13, 0), (4, 5, 0),
  (1, 3, 0), (1, 11, 0), (4, 43, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0),
  (4, 7, 0), (1, 3, 0), (1, 5, 0), (1, 19, 0), (1, 3, 0), (1, 13, 0), (1, 7, 0), (1, 3, 0),
  (4, 19, 0), (1, 17, 0), (1, 3, 0), (1, 29, 0), (1, 5, 0), (1, 3, 0), (1, 181, 0), (1, 11, 0),
  (1, 3, 0), (1, 5, 0), (1, 13, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0), (7, 1, 0),
  (1, 79, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0), (1, 131, 0), (1, 61, 0), (1, 3, 0),
  (1, 5, 0), (4, 41, 0), (1, 3, 0), (4, 7, 0), (4, 5, 0), (1, 3, 0), (1, 41, 0), (4, 11, 0),
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 83, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (1, 137, 0), (4, 5, 0), (1, 3, 0), (4, 17, 0), (1, 97, 0), (1, 3, 0),
  (1, 67, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 17, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0),
  (1, 3, 0), (1, 113, 0), (4, 5, 0), (1, 3, 0), (4, 13, 0), (1, 7, 0), (1, 3, 0), (1, 23, 0),
  (1, 5, 0), (1, 3, 0), (1, 43, 0), (4, 31, 0), (1, 3, 0), (1, 5, 0), (4, 127, 0), (1, 3, 0),
  (4, 43, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 7, 0), (1, 3, 0), (1, 109, 0), (1, 5, 0),
  (1, 3, 0), (1, 37, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 179, 0), (1, 3, 0), (1, 149, 0),
  (1, 13, 0), (1, 3, 0), (1, 19, 0), (1, 211, 0), (1, 3, 0), (1, 73, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (1, 101, 0), (1, 3, 0), (1, 5, 0), (4, 157, 0), (1, 3, 0), (1, 31, 0), (1, 7, 0),
  (1, 3, 0), (7, 1, 0), (1, 11, 0), (1, 3, 0), (1, 47, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0),
  (1, 41, 0), (1, 3, 0), (1, 5, 0), (1, 67, 0), (1, 3, 0), (1, 7, 0), (1, 37, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_283_length : edge_283.length = 176 := by rfl

set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [] forbid core noSupplier tokens edge_283 = true := by
  apply allEdgeWitnesses_of_linear 283 [] forbid core noSupplier tokens edge_283
  decide

def edge_463 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (7, 1, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (1, 13, 0), (1, 47, 0), (1, 3, 0), (1, 41, 0), (4, 13, 0), (1, 3, 0), (1, 17, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 73, 0), (1, 3, 0), (1, 5, 0), (1, 13, 0), (1, 3, 0), (1, 71, 0),
  (1, 7, 0), (1, 3, 0), (1, 23, 0), (1, 11, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (4, 11, 0), (1, 19, 0), (1, 3, 0), (1, 5, 0), (4, 37, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0),
  (1, 3, 0), (4, 7, 0), (1, 29, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0),
  (1, 17, 0), (1, 3, 0), (1, 5, 0), (1, 179, 0), (1, 3, 0), (1, 31, 0), (4, 5, 0), (1, 3, 0),
  (1, 47, 0), (1, 43, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_463_length : edge_463.length = 63 := by rfl

set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [] forbid core noSupplier tokens edge_463 = true := by
  apply allEdgeWitnesses_of_linear 463 [] forbid core noSupplier tokens edge_463
  decide

def edge_487 : List (ℕ × ℕ × ℕ) := [
  (1, 7, 0), (1, 3, 0), (1, 23, 0), (1, 5, 0), (1, 3, 0), (7, 1, 0), (1, 17, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 13, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_487_length : edge_487.length = 15 := by rfl

set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [] forbid core noSupplier tokens edge_487 = true := by
  apply allEdgeWitnesses_of_linear 487 [] forbid core noSupplier tokens edge_487
  decide

def edge_751 : List (ℕ × ℕ × ℕ) := [
  (1, 19, 0), (1, 3, 0), (1, 5, 0), (0, 6007, 0), (1, 3, 0), (7, 1, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_751_length : edge_751.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [6007] forbid core noSupplier tokens edge_751 = true := by
  apply allEdgeWitnesses_of_linear 751 [6007] forbid core noSupplier tokens edge_751
  decide

def edge_1471 : List (ℕ × ℕ × ℕ) := [
  (1, 17, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 19, 0), (4, 7, 0), (1, 3, 0),
  (1, 11, 0), (1, 13, 0), (1, 3, 0), (1, 43, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 103, 0),
  (1, 3, 0), (1, 5, 0), (4, 19, 0), (1, 3, 0), (4, 7, 0), (1, 59, 0), (1, 3, 0), (7, 1, 0),
  (1, 7, 0), (1, 3, 0), (7, 1, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 11, 0), (1, 3, 0),
  (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_1471_length : edge_1471.length = 33 := by rfl

set_option maxRecDepth 4096 in
theorem edge_1471_checked :
    allEdgeWitnesses 1471 [] forbid core noSupplier tokens edge_1471 = true := by
  apply allEdgeWitnesses_of_linear 1471 [] forbid core noSupplier tokens edge_1471
  decide

def edge_2161 : List (ℕ × ℕ × ℕ) := [
  (1, 29, 0), (1, 3, 0), (1, 5, 0), (1, 59, 0), (1, 3, 0), (7, 1, 0), (4, 7, 0), (1, 3, 0),
  (1, 97, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 241, 0)
]

set_option maxRecDepth 4096 in
theorem edge_2161_length : edge_2161.length = 15 := by rfl

set_option maxRecDepth 4096 in
theorem edge_2161_checked :
    allEdgeWitnesses 2161 [] forbid core noSupplier tokens edge_2161 = true := by
  apply allEdgeWitnesses_of_linear 2161 [] forbid core noSupplier tokens edge_2161
  decide

def edge_5503 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (1, 137, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (7, 1, 0)
]

set_option maxRecDepth 4096 in
theorem edge_5503_length : edge_5503.length = 9 := by rfl

set_option maxRecDepth 4096 in
theorem edge_5503_checked :
    allEdgeWitnesses 5503 [] forbid core noSupplier tokens edge_5503 = true := by
  apply allEdgeWitnesses_of_linear 5503 [] forbid core noSupplier tokens edge_5503
  decide

def edge_6007 : List (ℕ × ℕ × ℕ) := [
  (1, 41, 0), (1, 3, 0), (1, 23, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 13, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_6007_length : edge_6007.length = 8 := by rfl

set_option maxRecDepth 4096 in
theorem edge_6007_checked :
    allEdgeWitnesses 6007 [] forbid core noSupplier tokens edge_6007 = true := by
  apply allEdgeWitnesses_of_linear 6007 [] forbid core noSupplier tokens edge_6007
  decide

theorem step {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c := by
  intro p hp c hc hdiv hleast
  by_cases h_53 : c = 53
  · subst c
    exact False.elim (ctx.absent 53 hc (by decide))
  by_cases h_5 : c = 5
  · subst c
    by_cases howner : p = 29
    · subst p
      rw [wv_5, bv_29, bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11 : c = 11
  · subst c
    by_cases howner : p = 43
    · subst p
      rw [wv_11, bv_43, bv_11]
      norm_num
    · exact False.elim (ctx.noUsed p hp 43 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23 : c = 23
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_23, bv_1471, bv_23]
        norm_num
      · rw [wv_23, bv_2161, bv_23]
        norm_num
    · have hcut : 2859 ≤ p := by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut := 2859) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23, bv_23]
      norm_num
  by_cases h_29 : c = 29
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_29, bv_463, bv_29]
      norm_num
    · have hcut : 913 ≤ p := by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut := 913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29, bv_29]
      norm_num
  by_cases h_31 : c = 31
  · subst c
    by_cases howner : p = 61
    · subst p
      rw [wv_31, bv_61, bv_31]
      norm_num
    · exact False.elim (ctx.noUsed p hp 61 (by decide) 31
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_43 : c = 43
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_43, bv_5503, bv_43]
      norm_num
    · have hcut : 9916 ≤ p := by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut := 9916) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43, bv_43]
      norm_num
  by_cases h_47 : c = 47
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_47, bv_751, bv_47]
      norm_num
    · have hcut : 1319 ≤ p := by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut := 1319) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47, bv_47]
      norm_num
  by_cases h_61 : c = 61
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_61, bv_487, bv_61]
      norm_num
    · have hcut : 918 ≤ p := by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut := 918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61, bv_61]
      norm_num
  by_cases h_71 : c = 71
  · subst c
    by_cases howner : p = 283
    · subst p
      rw [wv_71, bv_283, bv_71]
      norm_num
    · exact False.elim (ctx.noUsed p hp 283 (by decide) 71
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_127 : c = 127
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 71879 ≤ p := by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut := 71879) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127, bv_127]
      norm_num
  by_cases h_283 : c = 283
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99999 ≤ p := by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut := 99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283, bv_283]
      norm_num
  by_cases h_463 : c = 463
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 59261 ≤ p := by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut := 59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463, bv_463]
      norm_num
  by_cases h_487 : c = 487
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 15583 ≤ p := by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut := 15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487, bv_487]
      norm_num
  by_cases h_751 : c = 751
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_751, bv_6007, bv_751]
      norm_num
    · have hcut : 10726 ≤ p := by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut := 10726) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751, bv_751]
      norm_num
  by_cases h_1471 : c = 1471
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_1471_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99968 ≤ p := by
        rw [edge_1471_length] at ht
        omega
      apply potential_step_from_cut (cut := 99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1471, bv_1471]
      norm_num
  by_cases h_2161 : c = 2161
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_2161_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 69139 ≤ p := by
        rw [edge_2161_length] at ht
        omega
      apply potential_step_from_cut (cut := 69139) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_2161, bv_2161]
      norm_num
  by_cases h_5503 : c = 5503
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_5503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99965 ≤ p := by
        rw [edge_5503_length] at ht
        omega
      apply potential_step_from_cut (cut := 99965) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_5503, bv_5503]
      norm_num
  by_cases h_6007 : c = 6007
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_6007_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99980 ≤ p := by
        rw [edge_6007_length] at ht
        omega
      apply potential_step_from_cut (cut := 99980) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_6007, bv_6007]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_53, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_283, if_neg h_463, if_neg h_487, if_neg h_751, if_neg h_1471, if_neg h_2161, if_neg h_5503, if_neg h_6007]

end E11Forest.Case_seeded_missing_367
