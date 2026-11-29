import E11Common

/-! Concrete sparse potential certificate for seeded_missing_71.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_seeded_missing_71

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 67, 71, 83, 331, 661]
def core : List ℕ := [5, 11, 23, 29, 31, 43, 47, 61]
def noSupplier : List ℕ := []
def spent : ℕ := 5
def tokens : ℕ := 2
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(53, (7, 3, 0)), (79, (6, 5, 29)), (157, (3, 79, 0)), (179, (6, 5, 29)), (197, (6, 11, 43)), (211, (3, 53, 0)), (239, (6, 5, 29)), (251, (3, 7, 0)), (283, (3, 71, 0)), (307, (3, 7, 0)), (337, (5, 13, 0))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (199 / 200 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 53 then 1 else
  if p = 71 then 1 else
  if p = 5 then (15410188467 / 12500000000 : ℚ) else
  if p = 11 then (30555289233 / 27500000000 : ℚ) else
  if p = 23 then (104348731 / 100000000 : ℚ) else
  if p = 29 then (25812711 / 25000000 : ℚ) else
  if p = 31 then (101861123 / 96875000 : ℚ) else
  if p = 43 then (51181389 / 50000000 : ℚ) else
  if p = 47 then (20357243 / 20000000 : ℚ) else
  if p = 61 then (101861123 / 100000000 : ℚ) else
  if p = 127 then (50394709 / 50000000 : ℚ) else
  if p = 137 then (12562923 / 12500000 : ℚ) else
  if p = 173 then (50155351 / 50000000 : ℚ) else
  if p = 191 then (100022943 / 100000000 : ℚ) else
  if p = 257 then (99935767 / 100000000 : ℚ) else
  if p = 367 then (50205643 / 50000000 : ℚ) else
  if p = 463 then (20043873 / 20000000 : ℚ) else
  if p = 487 then (100218201 / 100000000 : ℚ) else
  if p = 547 then (100276481 / 100000000 : ℚ) else
  if p = 691 then (5011769 / 5000000 : ℚ) else
  if p = 733 then (100138429 / 100000000 : ℚ) else
  if p = 751 then (100166501 / 100000000 : ℚ) else
  if p = 1093 then (50046747 / 50000000 : ℚ) else
  if p = 1381 then (100090531 / 100000000 : ℚ) else
  default_potential rho p

theorem hv_5 : (5 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2) (by norm_num) (by norm_num)

theorem bv_5 : beta 5 = (15410188467 / 12500000000 : ℚ) := by
  norm_num [beta]

theorem wv_5 : weighted_factor rho 5 = (597 / 500 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_5]
  norm_num

theorem hv_11 : (11 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 4) (by norm_num) (by norm_num)

theorem bv_11 : beta 11 = (30555289233 / 27500000000 : ℚ) := by
  norm_num [beta]

theorem wv_11 : weighted_factor rho 11 = (597 / 550 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_11]
  norm_num

theorem hv_23 : (23 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 8) (by norm_num) (by norm_num)

theorem bv_23 : beta 23 = (104348731 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_23 : weighted_factor rho 23 = (597 / 575 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_23]
  norm_num

theorem hv_29 : (29 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 10) (by norm_num) (by norm_num)

theorem bv_29 : beta 29 = (25812711 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_29 : weighted_factor rho 29 = (597 / 580 : ℚ) := by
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

theorem bv_47 : beta 47 = (20357243 / 20000000 : ℚ) := by
  norm_num [beta]

theorem wv_47 : weighted_factor rho 47 = (1194 / 1175 : ℚ) := by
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

theorem bv_71 : beta 71 = (1 / 1 : ℚ) := by
  norm_num [beta]

theorem hv_127 : (127 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 128) (by norm_num) (by norm_num)

theorem bv_127 : beta 127 = (50394709 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_127 : weighted_factor rho 127 = (128 / 127 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_127]
  norm_num

theorem hv_137 : (137 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 46) (by norm_num) (by norm_num)

theorem bv_137 : beta 137 = (12562923 / 12500000 : ℚ) := by
  norm_num [beta]

theorem wv_137 : weighted_factor rho 137 = (13731 / 13700 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_137]
  norm_num

theorem hv_173 : (173 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 58) (by norm_num) (by norm_num)

theorem bv_173 : beta 173 = (50155351 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_173 : weighted_factor rho 173 = (17313 / 17300 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_173]
  norm_num

theorem hv_191 : (191 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 64) (by norm_num) (by norm_num)

theorem bv_191 : beta 191 = (100022943 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_191 : weighted_factor rho 191 = (4776 / 4775 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_191]
  norm_num

theorem hv_257 : (257 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 86) (by norm_num) (by norm_num)

theorem bv_257 : beta 257 = (99935767 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_257 : weighted_factor rho 257 = (25671 / 25700 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_257]
  norm_num

theorem hv_281 : (281 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 94) (by norm_num) (by norm_num)

theorem bv_281 : beta 281 = (9353 / 9350 : ℚ) := by
  change default_potential rho 281 = (9353 / 9350 : ℚ)
  unfold default_potential rho
  rw [hv_281]
  norm_num

theorem hv_347 : (347 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 116) (by norm_num) (by norm_num)

theorem bv_347 : beta 347 = (5771 / 5775 : ℚ) := by
  change default_potential rho 347 = (5771 / 5775 : ℚ)
  unfold default_potential rho
  rw [hv_347]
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

theorem hv_521 : (521 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 58) (by norm_num) (by norm_num)

theorem bv_521 : beta 521 = (3445287 / 3470000 : ℚ) := by
  change default_potential rho 521 = (3445287 / 3470000 : ℚ)
  unfold default_potential rho
  rw [hv_521]
  norm_num

theorem hv_547 : (547 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 548) (by norm_num) (by norm_num)

theorem bv_547 : beta 547 = (100276481 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_547 : weighted_factor rho 547 = (548 / 547 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_547]
  norm_num

theorem hv_563 : (563 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 188) (by norm_num) (by norm_num)

theorem bv_563 : beta 563 = (9353 / 9375 : ℚ) := by
  change default_potential rho 563 = (9353 / 9375 : ℚ)
  unfold default_potential rho
  rw [hv_563]
  norm_num

theorem hv_691 : (691 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 692) (by norm_num) (by norm_num)

theorem bv_691 : beta 691 = (5011769 / 5000000 : ℚ) := by
  norm_num [beta]

theorem wv_691 : weighted_factor rho 691 = (692 / 691 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_691]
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

theorem hv_761 : (761 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 254) (by norm_num) (by norm_num)

theorem bv_761 : beta 761 = (25273 / 25350 : ℚ) := by
  change default_potential rho 761 = (25273 / 25350 : ℚ)
  unfold default_potential rho
  rw [hv_761]
  norm_num

theorem hv_773 : (773 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 86) (by norm_num) (by norm_num)

theorem bv_773 : beta 773 = (5108529 / 5150000 : ℚ) := by
  change default_potential rho 773 = (5108529 / 5150000 : ℚ)
  unfold default_potential rho
  rw [hv_773]
  norm_num

theorem hv_1031 : (1031 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 344) (by norm_num) (by norm_num)

theorem bv_1031 : beta 1031 = (17114 / 17175 : ℚ) := by
  change default_potential rho 1031 = (17114 / 17175 : ℚ)
  unfold default_potential rho
  rw [hv_1031]
  norm_num

theorem hv_1093 : (1093 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 1094) (by norm_num) (by norm_num)

theorem bv_1093 : beta 1093 = (50046747 / 50000000 : ℚ) := by
  norm_num [beta]

theorem wv_1093 : weighted_factor rho 1093 = (1094 / 1093 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_1093]
  norm_num

theorem hv_1381 : (1381 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 1382) (by norm_num) (by norm_num)

theorem bv_1381 : beta 1381 = (100090531 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_1381 : weighted_factor rho 1381 = (1382 / 1381 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_1381]
  norm_num

theorem hv_1523 : (1523 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 508) (by norm_num) (by norm_num)

theorem bv_1523 : beta 1523 = (25273 / 25375 : ℚ) := by
  change default_potential rho 1523 = (25273 / 25375 : ℚ)
  unfold default_potential rho
  rw [hv_1523]
  norm_num

theorem hv_2063 : (2063 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 688) (by norm_num) (by norm_num)

theorem bv_2063 : beta 2063 = (34228 / 34375 : ℚ) := by
  change default_potential rho 2063 = (34228 / 34375 : ℚ)
  unfold default_potential rho
  rw [hv_2063]
  norm_num

theorem hv_2777 : (2777 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 926) (by norm_num) (by norm_num)

theorem bv_2777 : beta 2777 = (92137 / 92550 : ℚ) := by
  change default_potential rho 2777 = (92137 / 92550 : ℚ)
  unfold default_potential rho
  rw [hv_2777]
  norm_num

theorem hv_3083 : (3083 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1028) (by norm_num) (by norm_num)

theorem bv_3083 : beta 3083 = (51143 / 51375 : ℚ) := by
  change default_potential rho 3083 = (51143 / 51375 : ℚ)
  unfold default_potential rho
  rw [hv_3083]
  norm_num

theorem hv_4127 : (4127 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1376) (by norm_num) (by norm_num)

theorem bv_4127 : beta 4127 = (68456 / 68775 : ℚ) := by
  change default_potential rho 4127 = (68456 / 68775 : ℚ)
  unfold default_potential rho
  rw [hv_4127]
  norm_num

theorem hv_4397 : (4397 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1466) (by norm_num) (by norm_num)

theorem bv_4397 : beta 4397 = (145867 / 146550 : ℚ) := by
  change default_potential rho 4397 = (145867 / 146550 : ℚ)
  unfold default_potential rho
  rw [hv_4397]
  norm_num

theorem hv_4583 : (4583 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1528) (by norm_num) (by norm_num)

theorem bv_4583 : beta 4583 = (76018 / 76375 : ℚ) := by
  change default_potential rho 4583 = (76018 / 76375 : ℚ)
  unfold default_potential rho
  rw [hv_4583]
  norm_num

theorem hv_5843 : (5843 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1948) (by norm_num) (by norm_num)

theorem bv_5843 : beta 5843 = (96913 / 97375 : ℚ) := by
  change default_potential rho 5843 = (96913 / 97375 : ℚ)
  unfold default_potential rho
  rw [hv_5843]
  norm_num

theorem hv_8191 : (8191 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 8192) (by norm_num) (by norm_num)

theorem bv_8191 : beta 8191 = (4096 / 4095 : ℚ) := by
  change default_potential rho 8191 = (4096 / 4095 : ℚ)
  unfold default_potential rho
  rw [hv_8191]
  norm_num

theorem hv_13751 : (13751 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 1528) (by norm_num) (by norm_num)

theorem bv_13751 : beta 13751 = (22691373 / 22917500 : ℚ) := by
  change default_potential rho 13751 = (22691373 / 22917500 : ℚ)
  unfold default_potential rho
  rw [hv_13751]
  norm_num

theorem hv_18287 : (18287 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 2032) (by norm_num) (by norm_num)

theorem bv_18287 : beta 18287 = (15087981 / 15238750 : ℚ) := by
  change default_potential rho 18287 = (15087981 / 15238750 : ℚ)
  unfold default_potential rho
  rw [hv_18287]
  norm_num

theorem hv_26387 : (26387 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 2932) (by norm_num) (by norm_num)

theorem bv_26387 : beta 26387 = (87082599 / 87955000 : ℚ) := by
  change default_potential rho 26387 = (87082599 / 87955000 : ℚ)
  unfold default_potential rho
  rw [hv_26387]
  norm_num

theorem hv_36671 : (36671 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 12224) (by norm_num) (by norm_num)

theorem bv_36671 : beta 36671 = (608144 / 611175 : ℚ) := by
  change default_potential rho 36671 = (608144 / 611175 : ℚ)
  unfold default_potential rho
  rw [hv_36671]
  norm_num

theorem hv_48767 : (48767 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16256) (by norm_num) (by norm_num)

theorem bv_48767 : beta 48767 = (808736 / 812775 : ℚ) := by
  change default_potential rho 48767 = (808736 / 812775 : ℚ)
  unfold default_potential rho
  rw [hv_48767]
  norm_num

theorem bounds {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, weighted_factor rho p ≤ beta p ∧
      beta p ≤ default_potential rho p := by
  intro p hp
  by_cases h_53 : p = 53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_71 : p = 71
  · subst p
    exact False.elim (ctx.absent 71 hp (by decide))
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
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
    norm_num
  by_cases h_137 : p = 137
  · subst p
    rw [wv_137, bv_137]
    unfold default_potential rho
    rw [hv_137]
    norm_num
  by_cases h_173 : p = 173
  · subst p
    rw [wv_173, bv_173]
    unfold default_potential rho
    rw [hv_173]
    norm_num
  by_cases h_191 : p = 191
  · subst p
    rw [wv_191, bv_191]
    unfold default_potential rho
    rw [hv_191]
    norm_num
  by_cases h_257 : p = 257
  · subst p
    rw [wv_257, bv_257]
    unfold default_potential rho
    rw [hv_257]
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
  by_cases h_547 : p = 547
  · subst p
    rw [wv_547, bv_547]
    unfold default_potential rho
    rw [hv_547]
    norm_num
  by_cases h_691 : p = 691
  · subst p
    rw [wv_691, bv_691]
    unfold default_potential rho
    rw [hv_691]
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
  by_cases h_1093 : p = 1093
  · subst p
    rw [wv_1093, bv_1093]
    unfold default_potential rho
    rw [hv_1093]
    norm_num
  by_cases h_1381 : p = 1381
  · subst p
    rw [wv_1381, bv_1381]
    unfold default_potential rho
    rw [hv_1381]
    norm_num
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_53, if_neg h_71, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_127, if_neg h_137, if_neg h_173, if_neg h_191, if_neg h_257, if_neg h_367, if_neg h_463, if_neg h_487, if_neg h_547, if_neg h_691, if_neg h_733, if_neg h_751, if_neg h_1093, if_neg h_1381]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le, le_rfl⟩

def edge_23 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 7, 0), (0, 137, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0), (0, 367, 0)
]

set_option maxRecDepth 4096 in
theorem edge_23_length : edge_23.length = 8 := by rfl

set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137, 367] forbid core noSupplier tokens edge_23 = true := by
  apply allEdgeWitnesses_of_linear 23 [137, 367] forbid core noSupplier tokens edge_23
  decide

def edge_29 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 5, 0), (0, 173, 0), (1, 3, 0), (1, 17, 0), (0, 347, 0), (1, 3, 0), (0, 463, 0),
  (0, 521, 0), (1, 3, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_29_length : edge_29.length = 11 := by rfl

set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173, 347, 463, 521] forbid core noSupplier tokens edge_29 = true := by
  apply allEdgeWitnesses_of_linear 29 [173, 347, 463, 521] forbid core noSupplier tokens edge_29
  decide

def edge_43 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 257, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
  (0, 773, 0), (4, 5, 0), (1, 3, 0), (0, 1031, 0), (4, 13, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 23, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0), (0, 2063, 0),
  (1, 7, 0), (1, 3, 0), (1, 11, 0), (1, 29, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (4, 11, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0), (4, 37, 0), (1, 3, 0), (1, 7, 0), (1, 19, 0),
  (1, 3, 0), (1, 23, 0), (5, 43, 0), (1, 3, 0), (1, 53, 0), (1, 5, 0), (1, 3, 0), (0, 4127, 0),
  (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 17, 0), (1, 3, 0), (7, 3, 0), (4, 5, 0), (1, 3, 0),
  (1, 13, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_43_length : edge_43.length = 63 := by rfl

set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257, 773, 1031, 2063, 4127] forbid core noSupplier tokens edge_43 = true := by
  apply allEdgeWitnesses_of_linear 43 [257, 773, 1031, 2063, 4127] forbid core noSupplier tokens edge_43
  decide

def edge_47 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 11, 0), (0, 281, 0), (1, 3, 0), (1, 7, 0), (0, 563, 0), (1, 3, 0), (0, 751, 0),
  (1, 5, 0), (1, 3, 0), (4, 11, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_47_length : edge_47.length = 12 := by rfl

set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281, 563, 751] forbid core noSupplier tokens edge_47 = true := by
  apply allEdgeWitnesses_of_linear 47 [281, 563, 751] forbid core noSupplier tokens edge_47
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
  (1, 11, 0), (1, 3, 0), (0, 761, 0), (1, 5, 0), (1, 3, 0), (0, 1523, 0), (4, 7, 0), (1, 3, 0),
  (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 11, 0), (4, 13, 0), (1, 3, 0), (1, 13, 0), (1, 17, 0),
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 37, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (7, 3, 0), (1, 13, 0), (1, 3, 0), (1, 19, 0), (4, 31, 0), (1, 3, 0),
  (1, 17, 0), (1, 5, 0), (1, 3, 0), (1, 41, 0), (4, 37, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0),
  (1, 3, 0), (4, 7, 0), (1, 67, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 73, 0),
  (1, 5, 0), (1, 3, 0), (4, 17, 0), (1, 47, 0), (1, 3, 0), (1, 5, 0), (1, 61, 0), (1, 3, 0),
  (1, 31, 0), (4, 29, 0), (1, 3, 0), (1, 7, 0), (4, 61, 0), (1, 3, 0), (4, 7, 0), (1, 5, 0),
  (1, 3, 0), (4, 11, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 23, 0), (1, 3, 0), (0, 18287, 0),
  (4, 73, 0), (1, 3, 0), (1, 43, 0), (1, 97, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (1, 59, 0), (1, 3, 0), (1, 5, 0), (4, 5, 0), (1, 3, 0), (1, 19, 0), (1, 7, 0),
  (1, 3, 0), (4, 5, 0), (1, 29, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (1, 37, 0),
  (1, 71, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (4, 103, 0), (1, 3, 0),
  (4, 5, 0), (1, 13, 0), (1, 3, 0), (7, 3, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (4, 7, 0),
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
    allEdgeWitnesses 127 [761, 1523, 18287, 48767] forbid core noSupplier tokens edge_127 = true := by
  apply allEdgeWitnesses_of_linear 127 [761, 1523, 18287, 48767] forbid core noSupplier tokens edge_127
  decide

def edge_137 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (0, 547, 0)
]

set_option maxRecDepth 4096 in
theorem edge_137_length : edge_137.length = 2 := by rfl

set_option maxRecDepth 4096 in
theorem edge_137_checked :
    allEdgeWitnesses 137 [547] forbid core noSupplier tokens edge_137 = true := by
  apply allEdgeWitnesses_of_linear 137 [547] forbid core noSupplier tokens edge_137
  decide

def edge_173 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (0, 691, 0)
]

set_option maxRecDepth 4096 in
theorem edge_173_length : edge_173.length = 2 := by rfl

set_option maxRecDepth 4096 in
theorem edge_173_checked :
    allEdgeWitnesses 173 [691] forbid core noSupplier tokens edge_173 = true := by
  apply allEdgeWitnesses_of_linear 173 [691] forbid core noSupplier tokens edge_173
  decide

def edge_191 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (1, 23, 0), (1, 29, 0), (1, 3, 0), (1, 5, 0),
  (1, 7, 0), (1, 3, 0), (4, 11, 0), (0, 4583, 0), (1, 3, 0), (4, 7, 0), (1, 17, 0), (1, 3, 0),
  (1, 43, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 13, 0), (1, 3, 0), (1, 5, 0), (1, 89, 0),
  (1, 3, 0), (4, 13, 0), (7, 3, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0), (1, 3, 0), (1, 17, 0),
  (1, 5, 0), (1, 3, 0), (1, 29, 0), (0, 13751, 0), (1, 3, 0), (1, 5, 0), (4, 13, 0), (1, 3, 0),
  (4, 41, 0), (1, 61, 0), (1, 3, 0), (1, 7, 0), (4, 5, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0),
  (1, 3, 0), (1, 71, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (7, 3, 0), (1, 3, 0), (4, 7, 0),
  (4, 19, 0), (1, 3, 0), (1, 31, 0), (1, 13, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0),
  (1, 7, 0), (1, 17, 0), (1, 3, 0), (1, 5, 0), (4, 23, 0), (1, 3, 0), (1, 37, 0), (1, 7, 0),
  (1, 3, 0), (1, 23, 0), (4, 5, 0), (1, 3, 0), (1, 67, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0),
  (7, 3, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0), (1, 7, 0), (1, 167, 0), (1, 3, 0),
  (4, 89, 0), (1, 31, 0), (1, 3, 0), (1, 113, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (0, 36671, 0),
  (1, 3, 0), (1, 5, 0), (1, 13, 0), (1, 3, 0), (1, 41, 0), (1, 47, 0), (1, 3, 0), (4, 13, 0),
  (1, 19, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 109, 0), (1, 3, 0),
  (1, 5, 0), (1, 7, 0), (1, 3, 0), (1, 73, 0), (1, 11, 0), (1, 3, 0), (1, 131, 0), (1, 23, 0),
  (1, 3, 0), (1, 29, 0), (1, 5, 0), (1, 3, 0), (1, 13, 0), (4, 7, 0), (1, 3, 0), (1, 5, 0),
  (4, 43, 0), (1, 3, 0), (1, 163, 0), (4, 11, 0), (1, 3, 0), (1, 17, 0), (1, 7, 0), (1, 3, 0),
  (1, 59, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (4, 47, 0), (1, 3, 0), (1, 5, 0), (1, 67, 0),
  (1, 3, 0), (1, 43, 0), (1, 233, 0), (1, 3, 0), (1, 7, 0), (1, 11, 0), (1, 3, 0), (1, 31, 0),
  (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 53, 0), (1, 3, 0),
  (1, 11, 0), (1, 19, 0), (1, 3, 0), (1, 13, 0), (4, 5, 0), (1, 3, 0), (4, 167, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 83, 0), (1, 3, 0), (1, 5, 0), (4, 29, 0), (1, 3, 0), (4, 11, 0),
  (1, 7, 0), (1, 3, 0), (1, 101, 0), (1, 29, 0), (1, 3, 0), (1, 37, 0), (1, 5, 0), (1, 3, 0),
  (1, 17, 0), (1, 227, 0), (1, 3, 0), (1, 5, 0), (1, 23, 0), (1, 3, 0), (1, 7, 0), (1, 71, 0),
  (1, 3, 0), (1, 11, 0), (4, 5, 0), (1, 3, 0), (3, 197, 0), (1, 5, 0), (1, 3, 0), (1, 19, 0),
  (4, 67, 0), (1, 3, 0), (1, 5, 0), (1, 149, 0), (1, 3, 0), (4, 103, 0), (1, 107, 0), (1, 3, 0),
  (1, 29, 0), (1, 97, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 5, 0), (1, 11, 0),
  (1, 3, 0), (1, 5, 0), (1, 7, 0), (1, 3, 0), (4, 13, 0), (1, 137, 0), (1, 3, 0), (1, 41, 0),
  (1, 61, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0), (1, 3, 0), (1, 103, 0), (4, 7, 0), (1, 3, 0),
  (1, 5, 0), (4, 13, 0), (1, 3, 0), (1, 17, 0), (4, 79, 0), (1, 3, 0), (3, 239, 0), (1, 7, 0),
  (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0), (1, 31, 0), (4, 41, 0), (1, 3, 0), (1, 5, 0),
  (1, 11, 0), (1, 3, 0), (3, 251, 0), (4, 7, 0), (1, 3, 0), (1, 7, 0), (1, 13, 0), (1, 3, 0),
  (1, 19, 0), (1, 5, 0), (1, 3, 0), (1, 11, 0), (1, 7, 0)
]

set_option maxRecDepth 4096 in
theorem edge_191_length : edge_191.length = 261 := by rfl

set_option maxRecDepth 4096 in
theorem edge_191_checked :
    allEdgeWitnesses 191 [4583, 13751, 36671] forbid core noSupplier tokens edge_191 = true := by
  apply allEdgeWitnesses_of_linear 191 [4583, 13751, 36671] forbid core noSupplier tokens edge_191
  decide

def edge_257 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 13, 0), (1, 23, 0), (1, 3, 0), (1, 7, 0), (0, 3083, 0), (1, 3, 0)
]

set_option maxRecDepth 4096 in
theorem edge_257_length : edge_257.length = 7 := by rfl

set_option maxRecDepth 4096 in
theorem edge_257_checked :
    allEdgeWitnesses 257 [3083] forbid core noSupplier tokens edge_257 = true := by
  apply allEdgeWitnesses_of_linear 257 [3083] forbid core noSupplier tokens edge_257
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
  (1, 5, 0), (1, 3, 0), (0, 2777, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 7, 0), (1, 3, 0),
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
    allEdgeWitnesses 463 [2777] forbid core noSupplier tokens edge_463 = true := by
  apply allEdgeWitnesses_of_linear 463 [2777] forbid core noSupplier tokens edge_463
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

def edge_547 : List (ℕ × ℕ × ℕ) := [
  (0, 1093, 0)
]

set_option maxRecDepth 4096 in
theorem edge_547_length : edge_547.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_547_checked :
    allEdgeWitnesses 547 [1093] forbid core noSupplier tokens edge_547 = true := by
  apply allEdgeWitnesses_of_linear 547 [1093] forbid core noSupplier tokens edge_547
  decide

def edge_691 : List (ℕ × ℕ × ℕ) := [
  (0, 1381, 0)
]

set_option maxRecDepth 4096 in
theorem edge_691_length : edge_691.length = 1 := by rfl

set_option maxRecDepth 4096 in
theorem edge_691_checked :
    allEdgeWitnesses 691 [1381] forbid core noSupplier tokens edge_691 = true := by
  apply allEdgeWitnesses_of_linear 691 [1381] forbid core noSupplier tokens edge_691
  decide

def edge_733 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (0, 4397, 0), (1, 11, 0), (1, 3, 0), (1, 5, 0), (1, 31, 0), (1, 3, 0),
  (1, 79, 0), (1, 107, 0), (1, 3, 0), (1, 7, 0), (1, 17, 0), (1, 3, 0), (1, 11, 0), (1, 5, 0),
  (1, 3, 0), (0, 26387, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 151, 0),
  (1, 67, 0), (1, 3, 0), (7, 3, 0), (4, 7, 0), (1, 3, 0), (1, 13, 0), (1, 5, 0), (1, 3, 0),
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
    allEdgeWitnesses 733 [4397, 26387] forbid core noSupplier tokens edge_733 = true := by
  apply allEdgeWitnesses_of_linear 733 [4397, 26387] forbid core noSupplier tokens edge_733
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

def edge_1093 : List (ℕ × ℕ × ℕ) := [
  (1, 5, 0), (1, 3, 0), (1, 79, 0), (1, 7, 0), (1, 3, 0), (1, 5, 0), (1, 11, 0), (1, 3, 0),
  (1, 103, 0), (4, 5, 0), (1, 3, 0), (1, 17, 0), (1, 157, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0),
  (1, 3, 0), (1, 7, 0), (1, 41, 0), (1, 3, 0), (1, 5, 0), (4, 11, 0), (1, 3, 0), (1, 23, 0),
  (1, 7, 0), (1, 3, 0), (7, 3, 0), (1, 97, 0), (1, 3, 0), (4, 5, 0), (1, 5, 0), (1, 3, 0),
  (1, 13, 0), (4, 17, 0), (1, 3, 0), (1, 5, 0), (1, 29, 0), (1, 3, 0), (1, 7, 0), (1, 11, 0),
  (1, 3, 0), (4, 7, 0), (4, 43, 0), (1, 3, 0), (4, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_1093_length : edge_1093.length = 45 := by rfl

set_option maxRecDepth 4096 in
theorem edge_1093_checked :
    allEdgeWitnesses 1093 [] forbid core noSupplier tokens edge_1093 = true := by
  apply allEdgeWitnesses_of_linear 1093 [] forbid core noSupplier tokens edge_1093
  decide

def edge_1381 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 0), (1, 3, 0), (1, 5, 0)
]

set_option maxRecDepth 4096 in
theorem edge_1381_length : edge_1381.length = 3 := by rfl

set_option maxRecDepth 4096 in
theorem edge_1381_checked :
    allEdgeWitnesses 1381 [] forbid core noSupplier tokens edge_1381 = true := by
  apply allEdgeWitnesses_of_linear 1381 [] forbid core noSupplier tokens edge_1381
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
  by_cases h_71 : c = 71
  · subst c
    exact False.elim (ctx.absent 71 hc (by decide))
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
      · rw [wv_23, bv_137, bv_23]
        norm_num
      · rw [wv_23, bv_367, bv_23]
        norm_num
    · have hcut : 399 ≤ p := by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut := 399) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23, bv_23]
      norm_num
  by_cases h_29 : c = 29
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_29, bv_173, bv_29]
        norm_num
      · rw [wv_29, bv_347, bv_29]
        norm_num
      · rw [wv_29, bv_463, bv_29]
        norm_num
      · rw [wv_29, bv_521, bv_29]
        norm_num
    · have hcut : 645 ≤ p := by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut := 645) rho_pos rho_le_one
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
      rcases ha with rfl | rfl | rfl | rfl | rfl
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
      rcases ha with rfl | rfl | rfl
      · rw [wv_47, bv_281, bv_47]
        norm_num
      · rw [wv_47, bv_563, bv_47]
        norm_num
      · rw [wv_47, bv_751, bv_47]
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
  by_cases h_127 : c = 127
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_127, bv_761, bv_127]
        norm_num
      · rw [wv_127, bv_1523, bv_127]
        norm_num
      · rw [wv_127, bv_18287, bv_127]
        norm_num
      · rw [wv_127, bv_48767, bv_127]
        norm_num
    · have hcut : 99968 ≤ p := by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut := 99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127, bv_127]
      norm_num
  by_cases h_137 : c = 137
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_137_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_137, bv_547, bv_137]
      norm_num
    · have hcut : 725 ≤ p := by
        rw [edge_137_length] at ht
        omega
      apply potential_step_from_cut (cut := 725) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_137, bv_137]
      norm_num
  by_cases h_173 : c = 173
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_173_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_173, bv_691, bv_173]
      norm_num
    · have hcut : 851 ≤ p := by
        rw [edge_173_length] at ht
        omega
      apply potential_step_from_cut (cut := 851) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_173, bv_173]
      norm_num
  by_cases h_191 : c = 191
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_191_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_191, bv_4583, bv_191]
        norm_num
      · rw [wv_191, bv_13751, bv_191]
        norm_num
      · rw [wv_191, bv_36671, bv_191]
        norm_num
    · have hcut : 99993 ≤ p := by
        rw [edge_191_length] at ht
        omega
      apply potential_step_from_cut (cut := 99993) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_191, bv_191]
      norm_num
  by_cases h_257 : c = 257
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_257_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_257, bv_3083, bv_257]
      norm_num
    · have hcut : 4111 ≤ p := by
        rw [edge_257_length] at ht
        omega
      apply potential_step_from_cut (cut := 4111) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_257, bv_257]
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
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_463, bv_2777, bv_463]
      norm_num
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
  by_cases h_547 : c = 547
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_547_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_547, bv_1093, bv_547]
      norm_num
    · have hcut : 2141 ≤ p := by
        rw [edge_547_length] at ht
        omega
      apply potential_step_from_cut (cut := 2141) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_547, bv_547]
      norm_num
  by_cases h_691 : c = 691
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_691_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst p
      rw [wv_691, bv_1381, bv_691]
      norm_num
    · have hcut : 2211 ≤ p := by
        rw [edge_691_length] at ht
        omega
      apply potential_step_from_cut (cut := 2211) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_691, bv_691]
      norm_num
  by_cases h_733 : c = 733
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_733_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_733, bv_4397, bv_733]
        norm_num
      · rw [wv_733, bv_26387, bv_733]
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
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 6007 ≤ p := by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut := 6007) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751, bv_751]
      norm_num
  by_cases h_1093 : c = 1093
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_1093_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 99958 ≤ p := by
        rw [edge_1093_length] at ht
        omega
      apply potential_step_from_cut (cut := 99958) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1093, bv_1093]
      norm_num
  by_cases h_1381 : c = 1381
  · subst c
    obtain ha | ht := child_cases_of_witnesses ctx edge_1381_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut : 11047 ≤ p := by
        rw [edge_1381_length] at ht
        omega
      apply potential_step_from_cut (cut := 11047) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1381, bv_1381]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_53, if_neg h_71, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_47, if_neg h_61, if_neg h_127, if_neg h_137, if_neg h_173, if_neg h_191, if_neg h_257, if_neg h_367, if_neg h_463, if_neg h_487, if_neg h_547, if_neg h_691, if_neg h_733, if_neg h_751, if_neg h_1093, if_neg h_1381]

end E11Forest.Case_seeded_missing_71
