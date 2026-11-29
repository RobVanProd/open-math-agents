import E11Common

/-! Concrete sparse potential certificate for donor_109.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_donor_109

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 83, 331, 661]
def core : List ℕ := [5, 11, 109]
def noSupplier : List ℕ := []
def spent : ℕ := 2
def tokens : ℕ := 5
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(19, (6, 5, 109)), (41, (3, 7, 0)), (79, (6, 5, 109)), (97, (3, 7, 0)), (151, (3, 19, 0)), (157, (3, 79, 0)), (163, (3, 41, 0)), (193, (3, 97, 0)), (229, (6, 5, 109))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (124 / 125 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 5 then (1173207183 / 976562500 : ℚ) else
  if p = 11 then (1488 / 1375 : ℚ) else
  if p = 23 then (104078689 / 100000000 : ℚ) else
  if p = 31 then (26337449 / 25000000 : ℚ) else
  if p = 47 then (15872 / 15625 : ℚ) else
  if p = 61 then (51028807 / 50000000 : ℚ) else
  if p = 109 then (12615131 / 12500000 : ℚ) else
  if p = 127 then (100791163 / 100000000 : ℚ) else
  default_potential rho p

theorem hv_5 : (5 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_5 : beta 5 = (1173207183 / 976562500 : ℚ) := by
  norm_num [beta]

theorem wv_5 : weighted_factor rho 5 = (744 / 625 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5]
  norm_num

theorem hv_11 : (11 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 4) (by norm_num) (by norm_num)

theorem bv_11 : beta 11 = (1488 / 1375 : ℚ) := by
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

theorem hv_109 : (109 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 110) (by norm_num) (by norm_num)

theorem bv_109 : beta 109 = (12615131 / 12500000 : ℚ) := by
  norm_num [beta]

theorem wv_109 : weighted_factor rho 109 = (110 / 109 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_109]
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

theorem hv_281 : (281 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 94) (by norm_num) (by norm_num)

theorem bv_281 : beta 281 = (23312 / 23375 : ℚ) := by
  change default_potential rho 281 = (23312 / 23375 : ℚ)
  unfold default_potential rho
  rw [hv_281]
  norm_num

theorem hv_563 : (563 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 188) (by norm_num) (by norm_num)

theorem bv_563 : beta 563 = (46624 / 46875 : ℚ) := by
  change default_potential rho 563 = (46624 / 46875 : ℚ)
  unfold default_potential rho
  rw [hv_563]
  norm_num

theorem hv_653 : (653 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 218) (by norm_num) (by norm_num)

theorem bv_653 : beta 653 = (54064 / 54375 : ℚ) := by
  change default_potential rho 653 = (54064 / 54375 : ℚ)
  unfold default_potential rho
  rw [hv_653]
  norm_num

theorem hv_761 : (761 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 254) (by norm_num) (by norm_num)

theorem bv_761 : beta 761 = (62992 / 63375 : ℚ) := by
  change default_potential rho 761 = (62992 / 63375 : ℚ)
  unfold default_potential rho
  rw [hv_761]
  norm_num

theorem hv_1307 : (1307 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 436) (by norm_num) (by norm_num)

theorem bv_1307 : beta 1307 = (108128 / 108875 : ℚ) := by
  change default_potential rho 1307 = (108128 / 108875 : ℚ)
  unfold default_potential rho
  rw [hv_1307]
  norm_num

theorem hv_1523 : (1523 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 508) (by norm_num) (by norm_num)

theorem bv_1523 : beta 1523 = (125984 / 126875 : ℚ) := by
  change default_potential rho 1523 = (125984 / 126875 : ℚ)
  unfold default_potential rho
  rw [hv_1523]
  norm_num

theorem hv_3923 : (3923 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 436) (by norm_num) (by norm_num)

theorem bv_3923 : beta 3923 = (40223616 / 40859375 : ℚ) := by
  change default_potential rho 3923 = (40223616 / 40859375 : ℚ)
  unfold default_potential rho
  rw [hv_3923]
  norm_num

theorem hv_5231 : (5231 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1744) (by norm_num) (by norm_num)

theorem bv_5231 : beta 5231 = (432512 / 435875 : ℚ) := by
  change default_potential rho 5231 = (432512 / 435875 : ℚ)
  unfold default_potential rho
  rw [hv_5231]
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

theorem hv_10463 : (10463 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 3488) (by norm_num) (by norm_num)

theorem bv_10463 : beta 10463 = (27904 / 28125 : ℚ) := by
  change default_potential rho 10463 = (27904 / 28125 : ℚ)
  unfold default_potential rho
  rw [hv_10463]
  norm_num

theorem hv_17657 : (17657 + 1).factorization 3 = 4 := by
  exact v3_eq_of_mul (u := 218) (by norm_num) (by norm_num)

theorem bv_17657 : beta 17657 = (2783152438272 / 2873779296875 : ℚ) := by
  change default_potential rho 17657 = (2783152438272 / 2873779296875 : ℚ)
  unfold default_potential rho
  rw [hv_17657]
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

theorem hv_31391 : (31391 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 3488) (by norm_num) (by norm_num)

theorem bv_31391 : beta 31391 = (321788928 / 326984375 : ℚ) := by
  change default_potential rho 31391 = (321788928 / 326984375 : ℚ)
  unfold default_potential rho
  rw [hv_31391]
  norm_num

theorem hv_47087 : (47087 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 1744) (by norm_num) (by norm_num)

theorem bv_47087 : beta 47087 = (59852740608 / 61310546875 : ℚ) := by
  change default_potential rho 47087 = (59852740608 / 61310546875 : ℚ)
  unfold default_potential rho
  rw [hv_47087]
  norm_num

theorem hv_48767 : (48767 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16256) (by norm_num) (by norm_num)

theorem bv_48767 : beta 48767 = (4031488 / 4063875 : ℚ) := by
  change default_potential rho 48767 = (4031488 / 4063875 : ℚ)
  unfold default_potential rho
  rw [hv_48767]
  norm_num

theorem hv_52973 : (52973 + 1).factorization 3 = 5 := by
  exact v3_eq_of_mul (u := 218) (by norm_num) (by norm_num)

theorem bv_52973 : beta 52973 = (1035332707037184 / 1077728271484375 : ℚ) := by
  change default_potential rho 52973 = (1035332707037184 / 1077728271484375 : ℚ)
  unfold default_potential rho
  rw [hv_52973]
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
  by_cases h_109 : p = 109
  · subst p
    rw [wv_109, bv_109]
    unfold default_potential rho
    rw [hv_109]
    norm_num
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_47, if_neg h_61, if_neg h_109, if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩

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

def edge_109 : List (ℕ × ℕ × ℕ) := [
  (1, 7, 0), (1, 3, 0), (0, 653, 0), (1, 13, 0), (1, 3, 0), (0, 1307, 0), (1, 5, 0), (1, 3, 0),
  (1, 37, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (4, 13, 0), (1, 3, 0), (1, 7, 0), (1, 11, 0),
  (1, 3, 0), (0, 3923, 0), (1, 41, 0), (1, 3, 0), (1, 23, 0), (1, 5, 0), (1, 3, 0), (0, 5231, 0),
  (4, 5, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (1, 13, 0), (1, 29, 0), (1, 3, 0),
  (4, 11, 0), (4, 17, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 13, 0), (4, 5, 0),
  (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 17, 0), (1, 37, 0), (1, 3, 0), (0, 10463, 0),
  (1, 11, 0), (1, 3, 0), (4, 17, 0), (1, 5, 0), (1, 3, 0), (1, 79, 0), (1, 19, 0), (1, 3, 0),
  (1, 5, 0), (1, 47, 0), (1, 3, 0), (1, 11, 0), (4, 61, 0), (1, 3, 0), (1, 31, 0), (1, 7, 0),
  (1, 3, 0), (4, 11, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0),
  (4, 73, 0), (1, 3, 0), (4, 5, 0), (4, 19, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0),
  (0, 17657, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0),
  (1, 3, 0), (1, 23, 0), (1, 83, 0), (1, 3, 0), (1, 11, 0), (1, 31, 0), (1, 3, 0), (1, 17, 0),
  (1, 5, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (4, 103, 0), (1, 3, 0),
  (1, 47, 0), (1, 7, 0), (1, 3, 0), (1, 13, 0), (5, 109, 0), (1, 3, 0), (4, 37, 0), (1, 5, 0),
  (1, 3, 0), (4, 19, 0), (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 29, 0), (1, 3, 0), (1, 7, 0),
  (1, 13, 0), (1, 3, 0), (4, 41, 0), (4, 31, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 61, 0), (1, 17, 0), (1, 3, 0), (1, 5, 0), (1, 79, 0), (1, 3, 0), (4, 5, 0), (1, 23, 0),
  (1, 3, 0), (1, 67, 0), (1, 157, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (0, 31391, 0),
  (1, 73, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 19, 0), (3, 151, 0), (1, 3, 0),
  (4, 17, 0), (1, 59, 0), (1, 3, 0), (1, 31, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 13, 0),
  (1, 3, 0), (1, 5, 0), (3, 163, 0), (1, 3, 0), (4, 5, 0), (4, 83, 0), (1, 3, 0), (1, 53, 0),
  (1, 7, 0), (1, 3, 0), (4, 19, 0), (1, 5, 0), (1, 3, 0), (1, 83, 0), (4, 5, 0), (1, 3, 0),
  (1, 5, 0), (4, 89, 0), (1, 3, 0), (4, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 23, 0),
  (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0),
  (3, 193, 0), (1, 3, 0), (4, 5, 0), (4, 7, 0), (1, 3, 0), (1, 17, 0), (1, 13, 0), (1, 3, 0),
  (1, 43, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0), (1, 23, 0), (1, 3, 0), (1, 5, 0), (4, 13, 0),
  (1, 3, 0), (4, 5, 0), (1, 7, 0), (1, 3, 0), (1, 59, 0), (1, 11, 0), (1, 3, 0), (0, 47087, 0),
  (1, 5, 0), (1, 3, 0), (4, 73, 0), (1, 199, 0), (1, 3, 0), (1, 5, 0), (1, 173, 0), (1, 3, 0),
  (1, 7, 0), (1, 19, 0), (1, 3, 0), (1, 23, 0), (3, 229, 0), (1, 3, 0), (1, 37, 0), (1, 5, 0),
  (1, 3, 0), (1, 29, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (1, 13, 0), (1, 3, 0), (1, 113, 0),
  (1, 107, 0), (1, 3, 0), (0, 52973, 0), (1, 43, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0),
  (1, 17, 0), (4, 5, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (4, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_109_length : edge_109.length = 255 := by rfl

set_option maxRecDepth 4096 in
theorem edge_109_checked :
    allEdgeWitnesses 109 [653, 1307, 3923, 5231, 10463, 17657, 31391, 47087, 52973] forbid core noSupplier tokens edge_109 = true := by
  apply allEdgeWitnesses_of_linear 109 [653, 1307, 3923, 5231, 10463, 17657, 31391, 47087, 52973] forbid core noSupplier tokens edge_109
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
    by_cases howner : p = 109
    · subst p
      rw [wv_5, bv_109, bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 109 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11 : c = 11
  · subst c
    by_cases howner : p = 109
    · subst p
      have hbad := hleast 5 (by norm_num) (by decide) (by decide) (by decide)
      omega
    · exact False.elim (ctx.noUsed p hp 109 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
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
  by_cases h_109 : c = 109
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_109_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_109, bv_653, bv_109]
        norm_num
      · rw [wv_109, bv_1307, bv_109]
        norm_num
      · rw [wv_109, bv_3923, bv_109]
        norm_num
      · rw [wv_109, bv_5231, bv_109]
        norm_num
      · rw [wv_109, bv_10463, bv_109]
        norm_num
      · rw [wv_109, bv_17657, bv_109]
        norm_num
      · rw [wv_109, bv_31391, bv_109]
        norm_num
      · rw [wv_109, bv_47087, bv_109]
        norm_num
      · rw [wv_109, bv_52973, bv_109]
        norm_num
    · have hcut : 55806 ≤ p := by
        rw [edge_109_length] at ht
        omega
      apply potential_step_from_cut (cut := 55806) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_109, bv_109]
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
  simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_47, if_neg h_61, if_neg h_109, if_neg h_127]

end E11Forest.Case_donor_109
