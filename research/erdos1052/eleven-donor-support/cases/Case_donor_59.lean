import E11Common

/-! Concrete sparse potential certificate for donor_59.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_donor_59

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 83, 331, 661]
def core : List ℕ := [5, 59]
def noSupplier : List ℕ := []
def spent : ℕ := 2
def tokens : ℕ := 5
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(79, (6, 5, 59)), (157, (3, 79, 0))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (124 / 125 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 5 then (1876841277 / 1562500000 : ℚ) else
  if p = 11 then (55387569 / 50000000 : ℚ) else
  if p = 23 then (104078689 / 100000000 : ℚ) else
  if p = 31 then (26337449 / 25000000 : ℚ) else
  if p = 43 then (51181389 / 50000000 : ℚ) else
  if p = 47 then (15872 / 15625 : ℚ) else
  if p = 59 then (20181089 / 20000000 : ℚ) else
  if p = 61 then (51028807 / 50000000 : ℚ) else
  if p = 127 then (100791163 / 100000000 : ℚ) else
  default_potential rho p

theorem hv_5 : (5 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_5 : beta 5 = (1876841277 / 1562500000 : ℚ) := by
  norm_num [beta]

theorem wv_5 : weighted_factor rho 5 = (744 / 625 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5]
  norm_num

theorem hv_11 : (11 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 4) (by norm_num) (by norm_num)

theorem bv_11 : beta 11 = (55387569 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_11 : weighted_factor rho 11 = (1488 / 1375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_11]
  norm_num

theorem hv_23 : (23 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_23 : beta 23 = (104078689 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_23 : weighted_factor rho 23 = (2976 / 2875 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_23]
  norm_num

theorem hv_31 : (31 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 32) (by norm_num) (by norm_num)

theorem bv_31 : beta 31 = (26337449 / 25000000 : ℚ) := by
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

theorem bv_47 : beta 47 = (15872 / 15625 : ℚ) := by
  norm_num [beta]

theorem wv_47 : weighted_factor rho 47 = (5952 / 5875 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_47]
  norm_num

theorem hv_53 : (53 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_53 : beta 53 = (68638464 / 68359375 : ℚ) := by
  change default_potential rho 53 = (68638464 / 68359375 : ℚ)
  unfold default_potential rho
  rw [hv_53]
  norm_num

theorem hv_59 : (59 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 20) (by norm_num) (by norm_num)

theorem bv_59 : beta 59 = (20181089 / 20000000 : ℚ) := by
  norm_num [beta]

theorem wv_59 : weighted_factor rho 59 = (1488 / 1475 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_59]
  norm_num

theorem hv_61 : (61 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 62) (by norm_num) (by norm_num)

theorem bv_61 : beta 61 = (51028807 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_61 : weighted_factor rho 61 = (62 / 61 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_61]
  norm_num

theorem hv_71 : (71 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_71 : beta 71 = (738048 / 734375 : ℚ) := by
  change default_potential rho 71 = (738048 / 734375 : ℚ)
  unfold default_potential rho
  rw [hv_71]
  norm_num

theorem hv_127 : (127 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 128) (by norm_num) (by norm_num)

theorem bv_127 : beta 127 = (100791163 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_127 : weighted_factor rho 127 = (128 / 127 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_127]
  norm_num

theorem hv_137 : (137 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 46) (by norm_num) (by norm_num)

theorem bv_137 : beta 137 = (11408 / 11375 : ℚ) := by
  change default_potential rho 137 = (11408 / 11375 : ℚ)
  unfold default_potential rho
  rw [hv_137]
  norm_num

theorem hv_257 : (257 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 86) (by norm_num) (by norm_num)

theorem bv_257 : beta 257 = (21328 / 21375 : ℚ) := by
  change default_potential rho 257 = (21328 / 21375 : ℚ)
  unfold default_potential rho
  rw [hv_257]
  norm_num

theorem hv_281 : (281 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 94) (by norm_num) (by norm_num)

theorem bv_281 : beta 281 = (23312 / 23375 : ℚ) := by
  change default_potential rho 281 = (23312 / 23375 : ℚ)
  unfold default_potential rho
  rw [hv_281]
  norm_num

theorem hv_353 : (353 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 118) (by norm_num) (by norm_num)

theorem bv_353 : beta 353 = (29264 / 29375 : ℚ) := by
  change default_potential rho 353 = (29264 / 29375 : ℚ)
  unfold default_potential rho
  rw [hv_353]
  norm_num

theorem hv_563 : (563 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 188) (by norm_num) (by norm_num)

theorem bv_563 : beta 563 = (46624 / 46875 : ℚ) := by
  change default_potential rho 563 = (46624 / 46875 : ℚ)
  unfold default_potential rho
  rw [hv_563]
  norm_num

theorem hv_761 : (761 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 254) (by norm_num) (by norm_num)

theorem bv_761 : beta 761 = (62992 / 63375 : ℚ) := by
  change default_potential rho 761 = (62992 / 63375 : ℚ)
  unfold default_potential rho
  rw [hv_761]
  norm_num

theorem hv_773 : (773 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 86) (by norm_num) (by norm_num)

theorem bv_773 : beta 773 = (7934016 / 8046875 : ℚ) := by
  change default_potential rho 773 = (7934016 / 8046875 : ℚ)
  unfold default_potential rho
  rw [hv_773]
  norm_num

theorem hv_1031 : (1031 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 344) (by norm_num) (by norm_num)

theorem bv_1031 : beta 1031 = (85312 / 85875 : ℚ) := by
  change default_potential rho 1031 = (85312 / 85875 : ℚ)
  unfold default_potential rho
  rw [hv_1031]
  norm_num

theorem hv_1061 : (1061 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 118) (by norm_num) (by norm_num)

theorem bv_1061 : beta 1061 = (10886208 / 11046875 : ℚ) := by
  change default_potential rho 1061 = (10886208 / 11046875 : ℚ)
  unfold default_potential rho
  rw [hv_1061]
  norm_num

theorem hv_1523 : (1523 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 508) (by norm_num) (by norm_num)

theorem bv_1523 : beta 1523 = (125984 / 126875 : ℚ) := by
  change default_potential rho 1523 = (125984 / 126875 : ℚ)
  unfold default_potential rho
  rw [hv_1523]
  norm_num

theorem hv_2063 : (2063 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 688) (by norm_num) (by norm_num)

theorem bv_2063 : beta 2063 = (170624 / 171875 : ℚ) := by
  change default_potential rho 2063 = (170624 / 171875 : ℚ)
  unfold default_potential rho
  rw [hv_2063]
  norm_num

theorem hv_4127 : (4127 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1376) (by norm_num) (by norm_num)

theorem bv_4127 : beta 4127 = (341248 / 343875 : ℚ) := by
  change default_potential rho 4127 = (341248 / 343875 : ℚ)
  unfold default_potential rho
  rw [hv_4127]
  norm_num

theorem hv_4643 : (4643 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 172) (by norm_num) (by norm_num)

theorem bv_4643 : beta 4643 = (5902907904 / 6044921875 : ℚ) := by
  change default_potential rho 4643 = (5902907904 / 6044921875 : ℚ)
  unfold default_potential rho
  rw [hv_4643]
  norm_num

theorem hv_6857 : (6857 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 254) (by norm_num) (by norm_num)

theorem bv_6857 : beta 6857 = (8717084928 / 8927734375 : ℚ) := by
  change default_potential rho 6857 = (8717084928 / 8927734375 : ℚ)
  unfold default_potential rho
  rw [hv_6857]
  norm_num

theorem hv_8191 : (8191 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 8192) (by norm_num) (by norm_num)

theorem bv_8191 : beta 8191 = (4096 / 4095 : ℚ) := by
  change default_potential rho 8191 = (4096 / 4095 : ℚ)
  unfold default_potential rho
  rw [hv_8191]
  norm_num

theorem hv_18287 : (18287 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 2032) (by norm_num) (by norm_num)

theorem bv_18287 : beta 18287 = (187464192 / 190484375 : ℚ) := by
  change default_potential rho 18287 = (187464192 / 190484375 : ℚ)
  unfold default_potential rho
  rw [hv_18287]
  norm_num

theorem hv_27431 : (27431 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 1016) (by norm_num) (by norm_num)

theorem bv_27431 : beta 27431 = (34868339712 / 35716796875 : ℚ) := by
  change default_potential rho 27431 = (34868339712 / 35716796875 : ℚ)
  unfold default_potential rho
  rw [hv_27431]
  norm_num

theorem hv_48767 : (48767 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16256) (by norm_num) (by norm_num)

theorem bv_48767 : beta 48767 = (4031488 / 4063875 : ℚ) := by
  change default_potential rho 48767 = (4031488 / 4063875 : ℚ)
  unfold default_potential rho
  rw [hv_48767]
  norm_num

theorem bounds {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, weighted_factor rho p ≤ beta p ∧
      beta p ≤ default_potential rho p := by
  intro p hp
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
  by_cases h_59 : p = 59
  · subst p
    rw [wv_59, bv_59]
    unfold default_potential rho
    rw [hv_59]
    norm_num
  by_cases h_61 : p = 61
  · subst p
    rw [wv_61, bv_61]
    unfold default_potential rho
    rw [hv_61]
    norm_num
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_59, if_neg h_61, if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩

def edge_11 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (0, 43, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_11_length : edge_11.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11 = true := by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide

def edge_23 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 7, 0), (0, 137, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_23_length : edge_23.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23 = true := by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide

def edge_31 : List (ℕ × ℕ × ℕ) := [
  (0, 61, 0)
]

set_option maxRecDepth 4096 in
theorem edge_31_length : edge_31.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31 = true := by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide

def edge_43 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 257, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (0, 773, 0), (4, 5, 0), (1, 3, 0), (0, 1031, 0), (4, 13, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 23, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0), (0, 2063, 0),
  (1, 7, 0), (1, 3, 0), (1, 11, 0), (1, 29, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (4, 11, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0), (4, 37, 0), (1, 3, 0), (1, 7, 0), (1, 19, 0),
  (1, 3, 0), (1, 23, 0), (5, 43, 0), (1, 3, 0), (1, 53, 0), (1, 5, 0), (1, 3, 0), (0, 4127, 0),
  (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (0, 4643, 0), (4, 5, 0), (1, 3, 0),
  (1, 13, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_43_length : edge_43.length = 63 := by rfl

set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257, 773, 1031, 2063, 4127, 4643] forbid core noSupplier tokens edge_43 = true := by
  apply allEdgeWitnesses_of_linear 43 [257, 773, 1031, 2063, 4127, 4643] forbid core noSupplier tokens edge_43
  decide

def edge_47 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 11, 0), (0, 281, 0), (1, 3, 0), (1, 7, 0), (0, 563, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_47_length : edge_47.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281, 563] forbid core noSupplier tokens edge_47 = true := by
  apply allEdgeWitnesses_of_linear 47 [281, 563] forbid core noSupplier tokens edge_47
  decide

def edge_59 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 5, 0), (0, 353, 0), (1, 3, 0), (1, 19, 0), (1, 7, 0), (1, 3, 0), (1, 23, 0),
  (0, 1061, 0), (1, 3, 0), (4, 11, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 29, 0), (1, 3, 0),
  (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 7, 0), (1, 3, 0), (4, 23, 0), (1, 19, 0),
  (1, 3, 0), (4, 13, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0),
  (1, 17, 0), (1, 3, 0), (4, 5, 0), (1, 31, 0), (1, 3, 0), (4, 19, 0), (1, 43, 0), (1, 3, 0),
  (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 29, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0),
  (1, 3, 0), (1, 17, 0), (1, 11, 0), (1, 3, 0), (1, 13, 0), (1, 23, 0), (1, 3, 0), (4, 7, 0),
  (1, 5, 0), (1, 3, 0), (5, 59, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (4, 5, 0), (1, 13, 0), (1, 3, 0), (1, 71, 0), (1, 7, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_59_length : edge_59.length = 70 := by rfl

set_option maxRecDepth 4096 in
theorem edge_59_checked :
    allEdgeWitnesses 59 [353, 1061] forbid core noSupplier tokens edge_59 = true := by
  apply allEdgeWitnesses_of_linear 59 [353, 1061] forbid core noSupplier tokens edge_59
  decide

def edge_61 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_61_length : edge_61.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61 = true := by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide

def edge_127 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 0), (1, 3, 0), (0, 761, 0), (1, 5, 0), (1, 3, 0), (0, 1523, 0), (4, 7, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 11, 0), (4, 13, 0), (1, 3, 0), (1, 13, 0), (1, 17, 0),
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (0, 6857, 0), (1, 13, 0), (1, 3, 0), (1, 19, 0), (4, 31, 0), (1, 3, 0),
  (1, 17, 0), (1, 5, 0), (1, 3, 0), (1, 41, 0), (4, 37, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (4, 7, 0), (1, 67, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 73, 0),
  (1, 5, 0), (1, 3, 0), (4, 17, 0), (1, 47, 0), (1, 3, 0), (1, 5, 0), (1, 61, 0), (1, 3, 0),
  (1, 31, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (4, 61, 0), (1, 3, 0), (4, 7, 0), (1, 5, 0),
  (1, 3, 0), (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 23, 0), (1, 3, 0), (0, 18287, 0),
  (4, 73, 0), (1, 3, 0), (1, 43, 0), (1, 97, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (1, 59, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 19, 0), (1, 7, 0),
  (1, 3, 0), (4, 5, 0), (1, 29, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (1, 37, 0),
  (1, 71, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 103, 0), (1, 3, 0),
  (4, 5, 0), (1, 13, 0), (1, 3, 0), (0, 27431, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (4, 7, 0),
  (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (4, 13, 0), (1, 17, 0), (1, 3, 0), (1, 29, 0),
  (1, 73, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (5, 127, 0), (1, 3, 0),
  (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 13, 0), (1, 11, 0), (1, 3, 0), (1, 17, 0), (4, 17, 0),
  (1, 3, 0), (4, 23, 0), (1, 5, 0), (1, 3, 0), (1, 59, 0), (4, 71, 0), (1, 3, 0), (1, 5, 0),
  (1, 13, 0), (1, 3, 0), (4, 7, 0), (4, 37, 0), (1, 3, 0), (1, 31, 0), (1, 7, 0), (1, 3, 0),
  (4, 17, 0), (1, 5, 0), (1, 3, 0), (4, 13, 0), (3, 157, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (1, 23, 0), (1, 19, 0), (1, 3, 0), (1, 7, 0), (1, 11, 0), (1, 3, 0), (1, 71, 0),
  (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0),
  (1, 11, 0), (1, 29, 0), (1, 3, 0), (1, 131, 0), (1, 31, 0), (1, 3, 0), (1, 53, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (4, 11, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (0, 48767, 0),
  (1, 7, 0), (1, 3, 0), (4, 5, 0), (4, 7, 0), (1, 3, 0), (4, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 19, 0), (4, 101, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 7, 0), (1, 23, 0),
  (1, 3, 0), (1, 11, 0)
]

set_option maxRecDepth 4096 in
theorem edge_127_length : edge_127.length = 210 := by rfl

set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761, 1523, 6857, 18287, 27431, 48767] forbid core noSupplier tokens edge_127 = true := by
  apply allEdgeWitnesses_of_linear 127 [761, 1523, 6857, 18287, 27431, 48767] forbid core noSupplier tokens edge_127
  decide

theorem step {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c := by
  intro p hp c hc hdiv hleast
  by_cases h_5 : c = 5
  · subst c
    by_cases howner : p = 59
    · subst p
      rw [wv_5, bv_59, bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 59 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11 : c = 11
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_11, bv_43, bv_11]
      norm_num
    · have hcut : 86 ≤ p := by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut := 86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11, bv_11]
      norm_num
  by_cases h_23 : c = 23
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_23, bv_137, bv_23]
      norm_num
    · have hcut : 367 ≤ p := by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut := 367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23, bv_23]
      norm_num
  by_cases h_31 : c = 31
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_31, bv_61, bv_31]
      norm_num
    · have hcut : 99 ≤ p := by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut := 99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31, bv_31]
      norm_num
  by_cases h_43 : c = 43
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43, bv_257, bv_43]
        norm_num
      · rw [wv_43, bv_773, bv_43]
        norm_num
      · rw [wv_43, bv_1031, bv_43]
        norm_num
      · rw [wv_43, bv_2063, bv_43]
        norm_num
      · rw [wv_43, bv_4127, bv_43]
        norm_num
      · rw [wv_43, bv_4643, bv_43]
        norm_num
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
      rcases ha with rfl | rfl
      · rw [wv_47, bv_281, bv_47]
        norm_num
      · rw [wv_47, bv_563, bv_47]
        norm_num
    · have hcut : 751 ≤ p := by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut := 751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47, bv_47]
      norm_num
  by_cases h_59 : c = 59
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_59_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_59, bv_353, bv_59]
        norm_num
      · rw [wv_59, bv_1061, bv_59]
        norm_num
    · have hcut : 8377 ≤ p := by
        rw [edge_59_length] at ht
        omega
      apply potential_step_from_cut (cut := 8377) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_59, bv_59]
      norm_num
  by_cases h_61 : c = 61
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 487 ≤ p := by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut := 487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61, bv_61]
      norm_num
  by_cases h_127 : c = 127
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127, bv_761, bv_127]
        norm_num
      · rw [wv_127, bv_1523, bv_127]
        norm_num
      · rw [wv_127, bv_6857, bv_127]
        norm_num
      · rw [wv_127, bv_18287, bv_127]
        norm_num
      · rw [wv_127, bv_27431, bv_127]
        norm_num
      · rw [wv_127, bv_48767, bv_127]
        norm_num
    · have hcut : 53592 ≤ p := by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut := 53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127, bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_59, if_neg h_61, if_neg h_127]

end E11Forest.Case_donor_59
