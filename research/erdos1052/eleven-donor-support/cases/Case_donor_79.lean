import E11Common

/-! Concrete sparse potential certificate for donor_79.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_donor_79

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 83, 331, 661]
def core : List ℕ := [5, 79]
def noSupplier : List ℕ := []
def spent : ℕ := 1
def tokens : ℕ := 6
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(19, (6, 5, 79)), (37, (3, 19, 0)), (73, (3, 37, 0))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (124 / 125 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 5 then (4756368099 / 3906250000 : ℚ) else
  if p = 11 then (110757223 / 100000000 : ℚ) else
  if p = 23 then (103938779 / 100000000 : ℚ) else
  if p = 31 then (52573483 / 50000000 : ℚ) else
  if p = 43 then (6396639 / 6250000 : ℚ) else
  if p = 47 then (50732229 / 50000000 : ℚ) else
  if p = 53 then (6260843 / 6250000 : ℚ) else
  if p = 61 then (101861123 / 100000000 : ℚ) else
  if p = 71 then (12518379 / 12500000 : ℚ) else
  if p = 79 then (51143743 / 50000000 : ℚ) else
  if p = 127 then (100792457 / 100000000 : ℚ) else
  if p = 157 then (25252223 / 25000000 : ℚ) else
  if p = 211 then (100716329 / 100000000 : ℚ) else
  if p = 283 then (25088841 / 25000000 : ℚ) else
  if p = 313 then (20073919 / 20000000 : ℚ) else
  if p = 367 then (50205643 / 50000000 : ℚ) else
  if p = 421 then (100241251 / 100000000 : ℚ) else
  if p = 487 then (100218201 / 100000000 : ℚ) else
  if p = 733 then (100138429 / 100000000 : ℚ) else
  if p = 751 then (100151829 / 100000000 : ℚ) else
  if p = 2503 then (50024973 / 50000000 : ℚ) else
  if p = 5503 then (100020173 / 100000000 : ℚ) else
  if p = 6007 then (12502331 / 12500000 : ℚ) else
  if p = 6793 then (50008361 / 50000000 : ℚ) else
  default_potential rho p

theorem hv_5 : (5 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_5 : beta 5 = (4756368099 / 3906250000 : ℚ) := by
  norm_num [beta]

theorem wv_5 : weighted_factor rho 5 = (744 / 625 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5]
  norm_num

theorem hv_11 : (11 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 4) (by norm_num) (by norm_num)

theorem bv_11 : beta 11 = (110757223 / 100000000 : ℚ) := by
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

theorem hv_31 : (31 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 32) (by norm_num) (by norm_num)

theorem bv_31 : beta 31 = (52573483 / 50000000 : ℚ) := by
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

theorem bv_53 : beta 53 = (6260843 / 6250000 : ℚ) := by
  norm_num [beta]

theorem wv_53 : weighted_factor rho 53 = (102957696 / 103515625 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_53]
  norm_num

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

theorem bv_71 : beta 71 = (12518379 / 12500000 : ℚ) := by
  norm_num [beta]

theorem wv_71 : weighted_factor rho 71 = (1107072 / 1109375 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_71]
  norm_num

theorem hv_79 : (79 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 80) (by norm_num) (by norm_num)

theorem bv_79 : beta 79 = (51143743 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_79 : weighted_factor rho 79 = (80 / 79 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_79]
  norm_num

theorem hv_127 : (127 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 128) (by norm_num) (by norm_num)

theorem bv_127 : beta 127 = (100792457 / 100000000 : ℚ) := by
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

theorem hv_157 : (157 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 158) (by norm_num) (by norm_num)

theorem bv_157 : beta 157 = (25252223 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_157 : weighted_factor rho 157 = (158 / 157 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_157]
  norm_num

theorem hv_211 : (211 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 212) (by norm_num) (by norm_num)

theorem bv_211 : beta 211 = (100716329 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_211 : weighted_factor rho 211 = (212 / 211 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_211]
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

theorem hv_283 : (283 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 284) (by norm_num) (by norm_num)

theorem bv_283 : beta 283 = (25088841 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_283 : weighted_factor rho 283 = (284 / 283 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_283]
  norm_num

theorem hv_313 : (313 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 314) (by norm_num) (by norm_num)

theorem bv_313 : beta 313 = (20073919 / 20000000 : ℚ) := by
  norm_num [beta]

theorem wv_313 : weighted_factor rho 313 = (314 / 313 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_313]
  norm_num

theorem hv_367 : (367 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 368) (by norm_num) (by norm_num)

theorem bv_367 : beta 367 = (50205643 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_367 : weighted_factor rho 367 = (368 / 367 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_367]
  norm_num

theorem hv_421 : (421 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 422) (by norm_num) (by norm_num)

theorem bv_421 : beta 421 = (100241251 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_421 : weighted_factor rho 421 = (422 / 421 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_421]
  norm_num

theorem hv_487 : (487 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 488) (by norm_num) (by norm_num)

theorem bv_487 : beta 487 = (100218201 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_487 : weighted_factor rho 487 = (488 / 487 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_487]
  norm_num

theorem hv_563 : (563 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 188) (by norm_num) (by norm_num)

theorem bv_563 : beta 563 = (46624 / 46875 : ℚ) := by
  change default_potential rho 563 = (46624 / 46875 : ℚ)
  unfold default_potential rho
  rw [hv_563]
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

theorem bv_751 : beta 751 = (100151829 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_751 : weighted_factor rho 751 = (752 / 751 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_751]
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

theorem hv_1523 : (1523 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 508) (by norm_num) (by norm_num)

theorem bv_1523 : beta 1523 = (125984 / 126875 : ℚ) := by
  change default_potential rho 1523 = (125984 / 126875 : ℚ)
  unfold default_potential rho
  rw [hv_1523]
  norm_num

theorem hv_1697 : (1697 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 566) (by norm_num) (by norm_num)

theorem bv_1697 : beta 1697 = (140368 / 141375 : ℚ) := by
  change default_potential rho 1697 = (140368 / 141375 : ℚ)
  unfold default_potential rho
  rw [hv_1697]
  norm_num

theorem hv_1877 : (1877 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 626) (by norm_num) (by norm_num)

theorem bv_1877 : beta 1877 = (155248 / 156375 : ℚ) := by
  change default_potential rho 1877 = (155248 / 156375 : ℚ)
  unfold default_potential rho
  rw [hv_1877]
  norm_num

theorem hv_2063 : (2063 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 688) (by norm_num) (by norm_num)

theorem bv_2063 : beta 2063 = (170624 / 171875 : ℚ) := by
  change default_potential rho 2063 = (170624 / 171875 : ℚ)
  unfold default_potential rho
  rw [hv_2063]
  norm_num

theorem hv_2503 : (2503 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 2504) (by norm_num) (by norm_num)

theorem bv_2503 : beta 2503 = (50024973 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_2503 : weighted_factor rho 2503 = (2504 / 2503 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_2503]
  norm_num

theorem hv_4127 : (4127 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1376) (by norm_num) (by norm_num)

theorem bv_4127 : beta 4127 = (341248 / 343875 : ℚ) := by
  change default_potential rho 4127 = (341248 / 343875 : ℚ)
  unfold default_potential rho
  rw [hv_4127]
  norm_num

theorem hv_4397 : (4397 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1466) (by norm_num) (by norm_num)

theorem bv_4397 : beta 4397 = (363568 / 366375 : ℚ) := by
  change default_potential rho 4397 = (363568 / 366375 : ℚ)
  unfold default_potential rho
  rw [hv_4397]
  norm_num

theorem hv_4643 : (4643 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 172) (by norm_num) (by norm_num)

theorem bv_4643 : beta 4643 = (5902907904 / 6044921875 : ℚ) := by
  change default_potential rho 4643 = (5902907904 / 6044921875 : ℚ)
  unfold default_potential rho
  rw [hv_4643]
  norm_num

theorem hv_5051 : (5051 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1684) (by norm_num) (by norm_num)

theorem bv_5051 : beta 5051 = (417632 / 420875 : ℚ) := by
  change default_potential rho 5051 = (417632 / 420875 : ℚ)
  unfold default_potential rho
  rw [hv_5051]
  norm_num

theorem hv_5503 : (5503 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 5504) (by norm_num) (by norm_num)

theorem bv_5503 : beta 5503 = (100020173 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_5503 : weighted_factor rho 5503 = (5504 / 5503 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5503]
  norm_num

theorem hv_5843 : (5843 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1948) (by norm_num) (by norm_num)

theorem bv_5843 : beta 5843 = (483104 / 486875 : ℚ) := by
  change default_potential rho 5843 = (483104 / 486875 : ℚ)
  unfold default_potential rho
  rw [hv_5843]
  norm_num

theorem hv_6007 : (6007 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 6008) (by norm_num) (by norm_num)

theorem bv_6007 : beta 6007 = (12502331 / 12500000 : ℚ) := by
  norm_num [beta]

theorem wv_6007 : weighted_factor rho 6007 = (6008 / 6007 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_6007]
  norm_num

theorem hv_6791 : (6791 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2264) (by norm_num) (by norm_num)

theorem bv_6791 : beta 6791 = (561472 / 565875 : ℚ) := by
  change default_potential rho 6791 = (561472 / 565875 : ℚ)
  unfold default_potential rho
  rw [hv_6791]
  norm_num

theorem hv_6793 : (6793 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 6794) (by norm_num) (by norm_num)

theorem bv_6793 : beta 6793 = (50008361 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_6793 : weighted_factor rho 6793 = (6794 / 6793 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_6793]
  norm_num

theorem hv_6857 : (6857 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 254) (by norm_num) (by norm_num)

theorem bv_6857 : beta 6857 = (8717084928 / 8927734375 : ℚ) := by
  change default_potential rho 6857 = (8717084928 / 8927734375 : ℚ)
  unfold default_potential rho
  rw [hv_6857]
  norm_num

theorem hv_7577 : (7577 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 842) (by norm_num) (by norm_num)

theorem bv_7577 : beta 7577 = (77679552 / 78921875 : ℚ) := by
  change default_potential rho 7577 = (77679552 / 78921875 : ℚ)
  unfold default_potential rho
  rw [hv_7577]
  norm_num

theorem hv_8191 : (8191 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 8192) (by norm_num) (by norm_num)

theorem bv_8191 : beta 8191 = (4096 / 4095 : ℚ) := by
  change default_potential rho 8191 = (4096 / 4095 : ℚ)
  unfold default_potential rho
  rw [hv_8191]
  norm_num

theorem hv_9011 : (9011 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 3004) (by norm_num) (by norm_num)

theorem bv_9011 : beta 9011 = (744992 / 750875 : ℚ) := by
  change default_potential rho 9011 = (744992 / 750875 : ℚ)
  unfold default_potential rho
  rw [hv_9011]
  norm_num

theorem hv_10103 : (10103 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 3368) (by norm_num) (by norm_num)

theorem bv_10103 : beta 10103 = (835264 / 841875 : ℚ) := by
  change default_potential rho 10103 = (835264 / 841875 : ℚ)
  unfold default_potential rho
  rw [hv_10103]
  norm_num

theorem hv_15017 : (15017 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 5006) (by norm_num) (by norm_num)

theorem bv_15017 : beta 15017 = (1241488 / 1251375 : ℚ) := by
  change default_potential rho 15017 = (1241488 / 1251375 : ℚ)
  unfold default_potential rho
  rw [hv_15017]
  norm_num

theorem hv_18287 : (18287 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 2032) (by norm_num) (by norm_num)

theorem bv_18287 : beta 18287 = (187464192 / 190484375 : ℚ) := by
  change default_potential rho 18287 = (187464192 / 190484375 : ℚ)
  unfold default_potential rho
  rw [hv_18287]
  norm_num

theorem hv_26387 : (26387 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 2932) (by norm_num) (by norm_num)

theorem bv_26387 : beta 26387 = (270494592 / 274859375 : ℚ) := by
  change default_potential rho 26387 = (270494592 / 274859375 : ℚ)
  unfold default_potential rho
  rw [hv_26387]
  norm_num

theorem hv_27431 : (27431 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 1016) (by norm_num) (by norm_num)

theorem bv_27431 : beta 27431 = (34868339712 / 35716796875 : ℚ) := by
  change default_potential rho 27431 = (34868339712 / 35716796875 : ℚ)
  unfold default_potential rho
  rw [hv_27431]
  norm_num

theorem hv_39581 : (39581 + 1).factorization 3 = 3 := by
  exact v3_eq_of_mul (u := 1466) (by norm_num) (by norm_num)

theorem bv_39581 : beta 39581 = (50311994112 / 51537109375 : ℚ) := by
  change default_potential rho 39581 = (50311994112 / 51537109375 : ℚ)
  unfold default_potential rho
  rw [hv_39581]
  norm_num

theorem hv_40751 : (40751 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 4528) (by norm_num) (by norm_num)

theorem bv_40751 : beta 40751 = (417735168 / 424484375 : ℚ) := by
  change default_potential rho 40751 = (417735168 / 424484375 : ℚ)
  unfold default_potential rho
  rw [hv_40751]
  norm_num

theorem hv_91691 : (91691 + 1).factorization 3 = 4 := by
  exact v3_eq_of_mul (u := 1132) (by norm_num) (by norm_num)

theorem bv_91691 : beta 91691 = (14451965872128 / 14923583984375 : ℚ) := by
  change default_potential rho 91691 = (14451965872128 / 14923583984375 : ℚ)
  unfold default_potential rho
  rw [hv_91691]
  norm_num

theorem hv_99053 : (99053 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 11006) (by norm_num) (by norm_num)

theorem bv_99053 : beta 99053 = (1015369536 / 1031796875 : ℚ) := by
  change default_potential rho 99053 = (1015369536 / 1031796875 : ℚ)
  unfold default_potential rho
  rw [hv_99053]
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
  by_cases h_53 : p = 53
  · subst p
    rw [wv_53, bv_53]
    unfold default_potential rho
    rw [hv_53]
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
  by_cases h_79 : p = 79
  · subst p
    rw [wv_79, bv_79]
    unfold default_potential rho
    rw [hv_79]
    norm_num
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
    norm_num
  by_cases h_157 : p = 157
  · subst p
    rw [wv_157, bv_157]
    unfold default_potential rho
    rw [hv_157]
    norm_num
  by_cases h_211 : p = 211
  · subst p
    rw [wv_211, bv_211]
    unfold default_potential rho
    rw [hv_211]
    norm_num
  by_cases h_283 : p = 283
  · subst p
    rw [wv_283, bv_283]
    unfold default_potential rho
    rw [hv_283]
    norm_num
  by_cases h_313 : p = 313
  · subst p
    rw [wv_313, bv_313]
    unfold default_potential rho
    rw [hv_313]
    norm_num
  by_cases h_367 : p = 367
  · subst p
    rw [wv_367, bv_367]
    unfold default_potential rho
    rw [hv_367]
    norm_num
  by_cases h_421 : p = 421
  · subst p
    rw [wv_421, bv_421]
    unfold default_potential rho
    rw [hv_421]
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
  by_cases h_2503 : p = 2503
  · subst p
    rw [wv_2503, bv_2503]
    unfold default_potential rho
    rw [hv_2503]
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
  by_cases h_6793 : p = 6793
  · subst p
    rw [wv_6793, bv_6793]
    unfold default_potential rho
    rw [hv_6793]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_53, if_neg h_61, if_neg h_71, if_neg h_79, if_neg h_127, if_neg h_157, if_neg h_211, if_neg h_283, if_neg h_313, if_neg h_367, if_neg h_421, if_neg h_487, if_neg h_733, if_neg h_751, if_neg h_2503, if_neg h_5503, if_neg h_6007, if_neg h_6793]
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
  (1, 3, 0), (1, 7, 0), (0, 137, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (0, 367, 0),
  (1, 7, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_23_length : edge_23.length = 10 := by rfl

set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137, 367] forbid core noSupplier tokens edge_23 = true := by
  apply allEdgeWitnesses_of_linear 23 [137, 367] forbid core noSupplier tokens edge_23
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
  (1, 13, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (0, 5503, 0),
  (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 17, 0), (1, 13, 0), (1, 3, 0), (1, 41, 0),
  (3, 73, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 19, 0), (0, 6793, 0), (1, 3, 0),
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
    allEdgeWitnesses 43 [257, 773, 1031, 2063, 4127, 4643, 5503, 6793] forbid core noSupplier tokens edge_43 = true := by
  apply allEdgeWitnesses_of_linear 43 [257, 773, 1031, 2063, 4127, 4643, 5503, 6793] forbid core noSupplier tokens edge_43
  decide

def edge_47 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 11, 0), (0, 281, 0), (1, 3, 0), (1, 7, 0), (0, 563, 0), (1, 3, 0), (0, 751, 0),
  (1, 5, 0), (1, 3, 0), (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_47_length : edge_47.length = 14 := by rfl

set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281, 563, 751] forbid core noSupplier tokens edge_47 = true := by
  apply allEdgeWitnesses_of_linear 47 [281, 563, 751] forbid core noSupplier tokens edge_47
  decide

def edge_53 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (0, 211, 0)
]

set_option maxRecDepth 4096 in
theorem edge_53_length : edge_53.length = 2 := by rfl

set_option maxRecDepth 4096 in
theorem edge_53_checked :
    allEdgeWitnesses 53 [211] forbid core noSupplier tokens edge_53 = true := by
  apply allEdgeWitnesses_of_linear 53 [211] forbid core noSupplier tokens edge_53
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
  (1, 3, 0), (0, 283, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_71_length : edge_71.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [283] forbid core noSupplier tokens edge_71 = true := by
  apply allEdgeWitnesses_of_linear 71 [283] forbid core noSupplier tokens edge_71
  decide

def edge_79 : List (ℕ × ℕ × ℕ) := [
  (0, 157, 0)
]

set_option maxRecDepth 4096 in
theorem edge_79_length : edge_79.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_79_checked :
    allEdgeWitnesses 79 [157] forbid core noSupplier tokens edge_79 = true := by
  apply allEdgeWitnesses_of_linear 79 [157] forbid core noSupplier tokens edge_79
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
  (4, 17, 0), (1, 5, 0), (1, 3, 0), (4, 13, 0)
]

set_option maxRecDepth 4096 in
theorem edge_127_length : edge_127.length = 156 := by rfl

set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761, 1523, 6857, 18287, 27431] forbid core noSupplier tokens edge_127 = true := by
  apply allEdgeWitnesses_of_linear 127 [761, 1523, 6857, 18287, 27431] forbid core noSupplier tokens edge_127
  decide

def edge_157 : List (ℕ × ℕ × ℕ) := [
  (0, 313, 0)
]

set_option maxRecDepth 4096 in
theorem edge_157_length : edge_157.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_157_checked :
    allEdgeWitnesses 157 [313] forbid core noSupplier tokens edge_157 = true := by
  apply allEdgeWitnesses_of_linear 157 [313] forbid core noSupplier tokens edge_157
  decide

def edge_211 : List (ℕ × ℕ × ℕ) := [
  (0, 421, 0)
]

set_option maxRecDepth 4096 in
theorem edge_211_length : edge_211.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_211_checked :
    allEdgeWitnesses 211 [421] forbid core noSupplier tokens edge_211 = true := by
  apply allEdgeWitnesses_of_linear 211 [421] forbid core noSupplier tokens edge_211
  decide

def edge_283 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 1697, 0), (1, 31, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0),
  (1, 11, 0), (4, 5, 0), (1, 3, 0), (0, 6791, 0), (1, 7, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0),
  (1, 3, 0), (1, 61, 0), (4, 19, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 17, 0),
  (4, 5, 0), (1, 3, 0), (1, 7, 0), (1, 13, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (1, 19, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 43, 0), (1, 3, 0), (4, 13, 0), (4, 5, 0),
  (1, 3, 0), (1, 11, 0), (4, 43, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0),
  (4, 7, 0), (1, 3, 0), (1, 5, 0), (1, 19, 0), (1, 3, 0), (1, 13, 0), (1, 7, 0), (1, 3, 0),
  (4, 19, 0), (1, 17, 0), (1, 3, 0), (1, 29, 0), (1, 5, 0), (1, 3, 0), (1, 181, 0), (1, 11, 0),
  (1, 3, 0), (1, 5, 0), (1, 13, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0), (0, 40751, 0),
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
  (1, 3, 0), (0, 91691, 0), (1, 11, 0), (1, 3, 0), (1, 47, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0),
  (1, 41, 0), (1, 3, 0), (1, 5, 0), (1, 67, 0), (1, 3, 0), (1, 7, 0), (1, 37, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_283_length : edge_283.length = 176 := by rfl

set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [1697, 6791, 40751, 91691] forbid core noSupplier tokens edge_283 = true := by
  apply allEdgeWitnesses_of_linear 283 [1697, 6791, 40751, 91691] forbid core noSupplier tokens edge_283
  decide

def edge_313 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 1877, 0), (0, 2503, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_313_length : edge_313.length = 6 := by rfl

set_option maxRecDepth 4096 in
theorem edge_313_checked :
    allEdgeWitnesses 313 [1877, 2503] forbid core noSupplier tokens edge_313 = true := by
  apply allEdgeWitnesses_of_linear 313 [1877, 2503] forbid core noSupplier tokens edge_313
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

def edge_421 : List (ℕ × ℕ × ℕ) := [
  (1, 29, 0), (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (0, 5051, 0), (1, 71, 0), (1, 3, 0),
  (0, 7577, 0), (4, 5, 0), (1, 3, 0), (0, 10103, 0), (1, 5, 0), (1, 3, 0), (1, 73, 0), (1, 19, 0),
  (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (4, 7, 0), (4, 11, 0), (1, 3, 0), (1, 11, 0),
  (1, 7, 0), (1, 3, 0), (1, 127, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (1, 43, 0), (1, 3, 0),
  (1, 5, 0), (4, 17, 0), (1, 3, 0), (1, 17, 0), (4, 37, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0),
  (1, 3, 0), (4, 7, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0),
  (4, 7, 0), (1, 3, 0), (1, 23, 0), (4, 13, 0), (1, 3, 0), (1, 19, 0), (4, 5, 0), (1, 3, 0),
  (1, 11, 0), (1, 5, 0), (1, 3, 0), (1, 7, 0), (4, 61, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_421_length : edge_421.length = 63 := by rfl

set_option maxRecDepth 4096 in
theorem edge_421_checked :
    allEdgeWitnesses 421 [5051, 7577, 10103] forbid core noSupplier tokens edge_421 = true := by
  apply allEdgeWitnesses_of_linear 421 [5051, 7577, 10103] forbid core noSupplier tokens edge_421
  decide

def edge_487 : List (ℕ × ℕ × ℕ) := [
  (1, 7, 0), (1, 3, 0), (1, 23, 0), (1, 5, 0), (1, 3, 0), (0, 5843, 0), (1, 17, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 13, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_487_length : edge_487.length = 15 := by rfl

set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [5843] forbid core noSupplier tokens edge_487 = true := by
  apply allEdgeWitnesses_of_linear 487 [5843] forbid core noSupplier tokens edge_487
  decide

def edge_733 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 4397, 0), (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0),
  (1, 79, 0), (1, 107, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0),
  (1, 3, 0), (0, 26387, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 151, 0),
  (1, 67, 0), (1, 3, 0), (0, 39581, 0), (4, 7, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0),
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
    allEdgeWitnesses 733 [4397, 26387, 39581] forbid core noSupplier tokens edge_733 = true := by
  apply allEdgeWitnesses_of_linear 733 [4397, 26387, 39581] forbid core noSupplier tokens edge_733
  decide

def edge_751 : List (ℕ × ℕ × ℕ) := [
  (1, 19, 0), (1, 3, 0), (1, 5, 0), (0, 6007, 0), (1, 3, 0), (0, 9011, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_751_length : edge_751.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [6007, 9011] forbid core noSupplier tokens edge_751 = true := by
  apply allEdgeWitnesses_of_linear 751 [6007, 9011] forbid core noSupplier tokens edge_751
  decide

def edge_2503 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 15017, 0)
]

set_option maxRecDepth 4096 in
theorem edge_2503_length : edge_2503.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_2503_checked :
    allEdgeWitnesses 2503 [15017] forbid core noSupplier tokens edge_2503 = true := by
  apply allEdgeWitnesses_of_linear 2503 [15017] forbid core noSupplier tokens edge_2503
  decide

def edge_5503 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (1, 137, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (0, 99053, 0)
]

set_option maxRecDepth 4096 in
theorem edge_5503_length : edge_5503.length = 9 := by rfl

set_option maxRecDepth 4096 in
theorem edge_5503_checked :
    allEdgeWitnesses 5503 [99053] forbid core noSupplier tokens edge_5503 = true := by
  apply allEdgeWitnesses_of_linear 5503 [99053] forbid core noSupplier tokens edge_5503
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

def edge_6793 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (1, 53, 0), (1, 31, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_6793_length : edge_6793.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_6793_checked :
    allEdgeWitnesses 6793 [] forbid core noSupplier tokens edge_6793 = true := by
  apply allEdgeWitnesses_of_linear 6793 [] forbid core noSupplier tokens edge_6793
  decide

theorem step {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c := by
  intro p hp c hc hdiv hleast
  by_cases h_5 : c = 5
  · subst c
    by_cases howner : p = 79
    · subst p
      rw [wv_5, bv_79, bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 79 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11 : c = 11
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_11, bv_43, bv_11]
      norm_num
    · have hcut : 87 ≤ p := by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut := 87) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11, bv_11]
      norm_num
  by_cases h_23 : c = 23
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_23, bv_137, bv_23]
        norm_num
      · rw [wv_23, bv_367, bv_23]
        norm_num
    · have hcut : 488 ≤ p := by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut := 488) rho_pos rho_le_one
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
    · have hcut : 109 ≤ p := by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut := 109) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31, bv_31]
      norm_num
  by_cases h_43 : c = 43
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · rw [wv_43, bv_5503, bv_43]
        norm_num
      · rw [wv_43, bv_6793, bv_43]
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
      rcases ha with rfl | rfl | rfl
      · rw [wv_47, bv_281, bv_47]
        norm_num
      · rw [wv_47, bv_563, bv_47]
        norm_num
      · rw [wv_47, bv_751, bv_47]
        norm_num
    · have hcut : 1319 ≤ p := by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut := 1319) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47, bv_47]
      norm_num
  by_cases h_53 : c = 53
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_53_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_53, bv_211, bv_53]
      norm_num
    · have hcut : 281 ≤ p := by
        rw [edge_53_length] at ht
        omega
      apply potential_step_from_cut (cut := 281) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_53, bv_53]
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
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_71, bv_283, bv_71]
      norm_num
    · have hcut : 564 ≤ p := by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut := 564) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71, bv_71]
      norm_num
  by_cases h_79 : c = 79
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_79_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_79, bv_157, bv_79]
      norm_num
    · have hcut : 200 ≤ p := by
        rw [edge_79_length] at ht
        omega
      apply potential_step_from_cut (cut := 200) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_79, bv_79]
      norm_num
  by_cases h_127 : c = 127
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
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
    · have hcut : 39874 ≤ p := by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut := 39874) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127, bv_127]
      norm_num
  by_cases h_157 : c = 157
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_157_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_157, bv_313, bv_157]
      norm_num
    · have hcut : 543 ≤ p := by
        rw [edge_157_length] at ht
        omega
      apply potential_step_from_cut (cut := 543) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_157, bv_157]
      norm_num
  by_cases h_211 : c = 211
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_211_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_211, bv_421, bv_211]
      norm_num
    · have hcut : 831 ≤ p := by
        rw [edge_211_length] at ht
        omega
      apply potential_step_from_cut (cut := 831) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_211, bv_211]
      norm_num
  by_cases h_283 : c = 283
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_283, bv_1697, bv_283]
        norm_num
      · rw [wv_283, bv_6791, bv_283]
        norm_num
      · rw [wv_283, bv_40751, bv_283]
        norm_num
      · rw [wv_283, bv_91691, bv_283]
        norm_num
    · have hcut : 99999 ≤ p := by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut := 99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283, bv_283]
      norm_num
  by_cases h_313 : c = 313
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_313_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_313, bv_1877, bv_313]
        norm_num
      · rw [wv_313, bv_2503, bv_313]
        norm_num
    · have hcut : 4006 ≤ p := by
        rw [edge_313_length] at ht
        omega
      apply potential_step_from_cut (cut := 4006) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_313, bv_313]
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
  by_cases h_421 : c = 421
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_421_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_421, bv_5051, bv_421]
        norm_num
      · rw [wv_421, bv_7577, bv_421]
        norm_num
      · rw [wv_421, bv_10103, bv_421]
        norm_num
    · have hcut : 53874 ≤ p := by
        rw [edge_421_length] at ht
        omega
      apply potential_step_from_cut (cut := 53874) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_421, bv_421]
      norm_num
  by_cases h_487 : c = 487
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_487, bv_5843, bv_487]
      norm_num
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
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_733, bv_4397, bv_733]
        norm_num
      · rw [wv_733, bv_26387, bv_733]
        norm_num
      · rw [wv_733, bv_39581, bv_733]
        norm_num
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
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_751, bv_6007, bv_751]
        norm_num
      · rw [wv_751, bv_9011, bv_751]
        norm_num
    · have hcut : 10726 ≤ p := by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut := 10726) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751, bv_751]
      norm_num
  by_cases h_2503 : c = 2503
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_2503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_2503, bv_15017, bv_2503]
      norm_num
    · have hcut : 20022 ≤ p := by
        rw [edge_2503_length] at ht
        omega
      apply potential_step_from_cut (cut := 20022) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_2503, bv_2503]
      norm_num
  by_cases h_5503 : c = 5503
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_5503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_5503, bv_99053, bv_5503]
      norm_num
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
  by_cases h_6793 : c = 6793
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_6793_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99968 ≤ p := by
        rw [edge_6793_length] at ht
        omega
      apply potential_step_from_cut (cut := 99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_6793, bv_6793]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_53, if_neg h_61, if_neg h_71, if_neg h_79, if_neg h_127, if_neg h_157, if_neg h_211, if_neg h_283, if_neg h_313, if_neg h_367, if_neg h_421, if_neg h_487, if_neg h_733, if_neg h_751, if_neg h_2503, if_neg h_5503, if_neg h_6007, if_neg h_6793]

end E11Forest.Case_donor_79
