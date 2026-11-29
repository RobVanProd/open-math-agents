import E11Common

/-! Concrete sparse potential certificate for seeded_missing_283.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_seeded_missing_283

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 83, 283, 331, 661]
def core : List ℕ := [5, 11, 23, 29, 31, 43, 47, 61, 71, 127]
def noSupplier : List ℕ := []
def spent : ℕ := 7
def tokens : ℕ := 0
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(13, (3, 7, 0)), (19, (6, 5, 29)), (37, (3, 19, 0)), (53, (7, 1, 0)), (73, (3, 37, 0)), (79, (6, 5, 29)), (89, (6, 5, 29)), (101, (3, 17, 0)), (103, (3, 13, 0)), (107, (7, 1, 0)), (149, (5, 5, 0)), (157, (3, 79, 0)), (179, (6, 5, 29)), (211, (3, 53, 0)), (227, (7, 1, 0)), (239, (6, 5, 29)), (307, (3, 7, 0)), (337, (5, 13, 0))]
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
  if p = 11 then (4759869177 / 4296875000 : ℚ) else
  if p = 23 then (103938779 / 100000000 : ℚ) else
  if p = 29 then (25711451 / 25000000 : ℚ) else
  if p = 31 then (101861123 / 96875000 : ℚ) else
  if p = 43 then (51181389 / 50000000 : ℚ) else
  if p = 47 then (50739661 / 50000000 : ℚ) else
  if p = 61 then (101861123 / 100000000 : ℚ) else
  if p = 71 then (4989897 / 5000000 : ℚ) else
  if p = 127 then (50394709 / 50000000 : ℚ) else
  if p = 367 then (50205643 / 50000000 : ℚ) else
  if p = 463 then (20043873 / 20000000 : ℚ) else
  if p = 487 then (100218201 / 100000000 : ℚ) else
  if p = 733 then (100138429 / 100000000 : ℚ) else
  if p = 751 then (100166501 / 100000000 : ℚ) else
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

theorem bv_11 : beta 11 = (4759869177 / 4296875000 : ℚ) := by
  norm_num [beta]

theorem wv_11 : weighted_factor rho 11 = (1488 / 1375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_11]
  norm_num

theorem hv_23 : (23 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_23 : beta 23 = (103938779 / 100000000 : ℚ) := by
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

theorem bv_43 : beta 43 = (51181389 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_43 : weighted_factor rho 43 = (44 / 43 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_43]
  norm_num

theorem hv_47 : (47 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16) (by norm_num) (by norm_num)

theorem bv_47 : beta 47 = (50739661 / 50000000 : ℚ) := by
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

theorem bv_71 : beta 71 = (4989897 / 5000000 : ℚ) := by
  norm_num [beta]

theorem wv_71 : weighted_factor rho 71 = (1107072 / 1109375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_71]
  norm_num

theorem hv_127 : (127 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 128) (by norm_num) (by norm_num)

theorem bv_127 : beta 127 = (50394709 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_127 : weighted_factor rho 127 = (128 / 127 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_127]
  norm_num

theorem hv_367 : (367 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 368) (by norm_num) (by norm_num)

theorem bv_367 : beta 367 = (50205643 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_367 : weighted_factor rho 367 = (368 / 367 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_367]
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

theorem hv_733 : (733 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 734) (by norm_num) (by norm_num)

theorem bv_733 : beta 733 = (100138429 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_733 : weighted_factor rho 733 = (734 / 733 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_733]
  norm_num

theorem hv_751 : (751 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 752) (by norm_num) (by norm_num)

theorem bv_751 : beta 751 = (100166501 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_751 : weighted_factor rho 751 = (752 / 751 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_751]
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
  by_cases h_367 : p = 367
  · subst p
    rw [wv_367, bv_367]
    unfold default_potential rho
    rw [hv_367]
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
  by_cases h_733 : p = 733
  · subst p
    rw [wv_733, bv_733]
    unfold default_potential rho
    rw [hv_733]
    norm_num
  by_cases h_751 : p = 751
  · subst p
    rw [wv_751, bv_751]
    unfold default_potential rho
    rw [hv_751]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_53, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_367, if_neg h_463, if_neg h_487, if_neg h_733, if_neg h_751]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩

def edge_23 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 7, 0), (7, 1, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (0, 367, 0),
  (1, 7, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_23_length : edge_23.length = 10 := by rfl

set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [367] forbid core noSupplier tokens edge_23 = true := by
  apply allEdgeWitnesses_of_linear 23 [367] forbid core noSupplier tokens edge_23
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
  (1, 13, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_43_length : edge_43.length = 63 := by rfl

set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [] forbid core noSupplier tokens edge_43 = true := by
  apply allEdgeWitnesses_of_linear 43 [] forbid core noSupplier tokens edge_43
  decide

def edge_47 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 11, 0), (7, 1, 0), (1, 3, 0), (1, 7, 0), (7, 1, 0), (1, 3, 0), (0, 751, 0),
  (1, 5, 0), (1, 3, 0), (4, 11, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_47_length : edge_47.length = 12 := by rfl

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

def edge_71 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (2, 283, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 23, 0), (1, 3, 0), (1, 5, 0),
  (7, 1, 0), (1, 3, 0), (1, 7, 0), (1, 13, 0), (1, 3, 0), (4, 7, 0), (4, 5, 0), (1, 3, 0),
  (1, 19, 0), (1, 5, 0), (1, 3, 0), (1, 17, 0), (1, 11, 0), (1, 3, 0), (1, 5, 0), (7, 1, 0),
  (1, 3, 0), (4, 13, 0), (7, 1, 0), (1, 3, 0), (1, 23, 0), (4, 5, 0), (1, 3, 0), (1, 7, 0),
  (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 19, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0),
  (4, 41, 0), (1, 67, 0), (1, 3, 0), (4, 11, 0), (4, 5, 0), (1, 3, 0), (4, 47, 0), (1, 5, 0),
  (1, 3, 0), (1, 31, 0), (1, 13, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (4, 7, 0),
  (4, 19, 0), (1, 3, 0), (4, 59, 0), (1, 7, 0), (1, 3, 0), (4, 31, 0), (1, 5, 0), (1, 3, 0),
  (1, 11, 0), (4, 11, 0), (1, 3, 0), (1, 5, 0), (1, 97, 0), (1, 3, 0), (1, 17, 0), (7, 1, 0),
  (1, 3, 0), (1, 7, 0), (1, 23, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (1, 37, 0),
  (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0), (4, 43, 0), (1, 11, 0), (1, 3, 0),
  (3, 89, 0), (1, 13, 0), (1, 3, 0), (4, 23, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0), (1, 43, 0),
  (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (3, 101, 0), (1, 7, 0), (1, 3, 0), (4, 13, 0),
  (1, 17, 0), (1, 3, 0), (3, 107, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (4, 37, 0), (1, 3, 0),
  (1, 5, 0), (4, 19, 0), (1, 3, 0), (1, 7, 0), (1, 37, 0), (1, 3, 0), (1, 61, 0), (1, 11, 0),
  (1, 3, 0), (1, 17, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (4, 7, 0), (1, 3, 0), (1, 5, 0),
  (1, 13, 0), (1, 3, 0), (1, 11, 0), (4, 11, 0), (1, 3, 0), (1, 53, 0), (1, 29, 0), (1, 3, 0),
  (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 103, 0), (4, 47, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0),
  (1, 3, 0), (3, 73, 0), (4, 7, 0), (1, 3, 0), (3, 149, 0), (1, 19, 0), (1, 3, 0), (1, 113, 0),
  (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 17, 0), (1, 3, 0), (1, 5, 0), (1, 107, 0), (1, 3, 0),
  (4, 7, 0), (7, 1, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 23, 0), (1, 5, 0),
  (1, 3, 0), (1, 101, 0), (4, 19, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0), (1, 67, 0),
  (1, 41, 0), (1, 3, 0), (1, 7, 0), (1, 61, 0), (1, 3, 0), (1, 43, 0), (1, 5, 0), (1, 3, 0),
  (1, 109, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 47, 0), (1, 3, 0), (1, 37, 0), (1, 137, 0),
  (1, 3, 0), (1, 13, 0), (4, 5, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0),
  (4, 67, 0), (1, 3, 0), (1, 5, 0), (1, 83, 0), (1, 3, 0), (3, 103, 0), (1, 7, 0), (1, 3, 0),
  (1, 59, 0), (4, 5, 0), (1, 3, 0), (4, 53, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (7, 1, 0),
  (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (1, 29, 0), (1, 3, 0), (1, 17, 0),
  (1, 43, 0), (1, 3, 0), (3, 227, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (4, 7, 0), (1, 3, 0),
  (1, 5, 0), (1, 149, 0), (1, 3, 0), (1, 23, 0), (1, 73, 0), (1, 3, 0), (3, 239, 0), (1, 53, 0),
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 19, 0), (1, 13, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (1, 29, 0), (1, 11, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_71_length : edge_71.length = 253 := by rfl

set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [] forbid core noSupplier tokens edge_71 = true := by
  apply allEdgeWitnesses_of_linear 71 [] forbid core noSupplier tokens edge_71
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
  (1, 3, 0), (1, 41, 0), (3, 283, 0), (1, 3, 0), (1, 191, 0), (4, 11, 0), (1, 3, 0), (1, 13, 0),
  (1, 5, 0), (1, 3, 0), (1, 7, 0), (4, 73, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0),
  (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 23, 0), (1, 13, 0), (1, 3, 0), (4, 101, 0), (1, 5, 0),
  (1, 3, 0), (4, 17, 0), (3, 307, 0), (1, 3, 0), (1, 5, 0), (1, 71, 0), (1, 3, 0), (1, 7, 0),
  (1, 107, 0), (1, 3, 0), (1, 19, 0), (4, 79, 0), (1, 3, 0), (1, 37, 0), (1, 5, 0), (1, 3, 0),
  (4, 107, 0), (1, 17, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 13, 0), (4, 41, 0),
  (1, 3, 0), (1, 79, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 31, 0),
  (3, 337, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 11, 0), (4, 7, 0), (1, 3, 0),
  (4, 5, 0), (1, 23, 0), (1, 3, 0), (1, 157, 0), (1, 5, 0), (1, 3, 0), (4, 13, 0), (1, 29, 0),
  (1, 3, 0), (1, 5, 0), (1, 37, 0), (1, 3, 0), (4, 7, 0), (3, 179, 0), (1, 3, 0), (1, 61, 0),
  (1, 7, 0), (1, 3, 0), (1, 137, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 31, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 19, 0), (1, 17, 0), (1, 3, 0), (1, 7, 0), (1, 43, 0),
  (1, 3, 0), (1, 67, 0), (1, 5, 0), (1, 3, 0), (1, 29, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0),
  (4, 5, 0), (1, 3, 0), (4, 43, 0), (1, 139, 0), (1, 3, 0), (1, 17, 0), (1, 19, 0), (1, 3, 0),
  (1, 173, 0)
]

set_option maxRecDepth 4096 in
theorem edge_127_length : edge_127.length = 393 := by rfl

set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [] forbid core noSupplier tokens edge_127 = true := by
  apply allEdgeWitnesses_of_linear 127 [] forbid core noSupplier tokens edge_127
  decide

def edge_367 : List (ℕ × ℕ × ℕ) := [
  (0, 733, 0)
]

set_option maxRecDepth 4096 in
theorem edge_367_length : edge_367.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_367_checked :
    allEdgeWitnesses 367 [733] forbid core noSupplier tokens edge_367 = true := by
  apply allEdgeWitnesses_of_linear 367 [733] forbid core noSupplier tokens edge_367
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

def edge_733 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (7, 1, 0), (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0),
  (1, 79, 0), (1, 107, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0),
  (1, 3, 0), (7, 1, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 151, 0),
  (1, 67, 0), (1, 3, 0), (7, 1, 0), (4, 7, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (4, 17, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (4, 13, 0), (1, 7, 0),
  (1, 3, 0), (1, 23, 0), (1, 13, 0), (1, 3, 0), (1, 41, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0),
  (1, 29, 0), (1, 3, 0), (1, 5, 0), (4, 13, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0),
  (4, 19, 0), (4, 29, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 17, 0),
  (1, 3, 0), (1, 5, 0), (4, 67, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_733_length : edge_733.length = 68 := by rfl

set_option maxRecDepth 4096 in
theorem edge_733_checked :
    allEdgeWitnesses 733 [] forbid core noSupplier tokens edge_733 = true := by
  apply allEdgeWitnesses_of_linear 733 [] forbid core noSupplier tokens edge_733
  decide

def edge_751 : List (ℕ × ℕ × ℕ) := [
  (1, 19, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_751_length : edge_751.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [] forbid core noSupplier tokens edge_751 = true := by
  apply allEdgeWitnesses_of_linear 751 [] forbid core noSupplier tokens edge_751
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
      subst p
      rw [wv_23, bv_367, bv_23]
      norm_num
    · have hcut : 488 ≤ p := by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut := 488) rho_pos rho_le_one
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
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 5503 ≤ p := by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut := 5503) rho_pos rho_le_one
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
    · have hcut : 1203 ≤ p := by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut := 1203) rho_pos rho_le_one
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
    obtain ha | ht := child_cases_of_witnesses ctx edge_71_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 36064 ≤ p := by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut := 36064) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71, bv_71]
      norm_num
  by_cases h_127 : c = 127
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99968 ≤ p := by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut := 99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127, bv_127]
      norm_num
  by_cases h_367 : c = 367
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_367_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_367, bv_733, bv_367]
      norm_num
    · have hcut : 1446 ≤ p := by
        rw [edge_367_length] at ht
        omega
      apply potential_step_from_cut (cut := 1446) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_367, bv_367]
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
  by_cases h_733 : c = 733
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_733_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99970 ≤ p := by
        rw [edge_733_length] at ht
        omega
      apply potential_step_from_cut (cut := 99970) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_733, bv_733]
      norm_num
  by_cases h_751 : c = 751
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 6007 ≤ p := by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut := 6007) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751, bv_751]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_53, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_367, if_neg h_463, if_neg h_487, if_neg h_733, if_neg h_751]

end E11Forest.Case_seeded_missing_283
