import E11Common

/-! Concrete sparse potential certificate for donor29_missing_47.
Numerical path design: Dolcruz; weighted framework: DPS0340.
This generated file proves every valuation, table entry, and transfer inequality. -/

namespace E11Forest.Case_donor29_missing_47

open Finset

def seedForbid : List ℕ := [2, 3, 7, 17, 47, 67, 83, 331, 661]
def core : List ℕ := [5, 29]
def noSupplier : List ℕ := []
def spent : ℕ := 2
def tokens : ℕ := 5
def dag : List (ℕ × (ℕ × ℕ × ℕ)) := [(79, (6, 5, 29)), (157, (3, 79, 0))]
def forbid : List ℕ := absenceDAGForbid seedForbid dag

theorem extend_context {R : Finset ℕ}
    (ctx : CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens := by
  exact absence_dag_sound (dag := dag) ctx (by decide)

def rho : ℚ := (124 / 125 : ℚ)
theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_le_one : rho ≤ 1 := by norm_num [rho]

def beta (p : ℕ) : ℚ :=
  if p = 47 then 1 else
  if p = 5 then (2391164943 / 1953125000 : ℚ) else
  if p = 11 then (55387569 / 50000000 : ℚ) else
  if p = 23 then (104078689 / 100000000 : ℚ) else
  if p = 29 then (25711451 / 25000000 : ℚ) else
  if p = 31 then (52573483 / 50000000 : ℚ) else
  if p = 43 then (51181389 / 50000000 : ℚ) else
  if p = 53 then (6260843 / 6250000 : ℚ) else
  if p = 61 then (101861123 / 100000000 : ℚ) else
  if p = 71 then (12518379 / 12500000 : ℚ) else
  if p = 127 then (100791163 / 100000000 : ℚ) else
  if p = 211 then (100716329 / 100000000 : ℚ) else
  if p = 283 then (25088841 / 25000000 : ℚ) else
  if p = 421 then (100241251 / 100000000 : ℚ) else
  if p = 463 then (20043873 / 20000000 : ℚ) else
  if p = 487 then (100218201 / 100000000 : ℚ) else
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

theorem bv_31 : beta 31 = (52573483 / 50000000 : ℚ) := by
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

theorem bv_47 : beta 47 = (1 / 1 : ℚ) := by
  norm_num [beta]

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

theorem hv_173 : (173 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 58) (by norm_num) (by norm_num)

theorem bv_173 : beta 173 = (14384 / 14375 : ℚ) := by
  change default_potential rho 173 = (14384 / 14375 : ℚ)
  unfold default_potential rho
  rw [hv_173]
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

theorem hv_283 : (283 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 284) (by norm_num) (by norm_num)

theorem bv_283 : beta 283 = (25088841 / 25000000 : ℚ) := by
  norm_num [beta]

theorem wv_283 : weighted_factor rho 283 = (284 / 283 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_283]
  norm_num

theorem hv_347 : (347 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 116) (by norm_num) (by norm_num)

theorem bv_347 : beta 347 = (28768 / 28875 : ℚ) := by
  change default_potential rho 347 = (28768 / 28875 : ℚ)
  unfold default_potential rho
  rw [hv_347]
  norm_num

theorem hv_421 : (421 + 1).factorization 3 = 0 := by
  exact v3_eq_of_mul (u := 422) (by norm_num) (by norm_num)

theorem bv_421 : beta 421 = (100241251 / 100000000 : ℚ) := by
  norm_num [beta]

theorem wv_421 : weighted_factor rho 421 = (422 / 421 : ℚ) := by
  unfold weighted_factor rho
  rw [hv_421]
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

theorem bv_521 : beta 521 = (5350848 / 5421875 : ℚ) := by
  change default_potential rho 521 = (5350848 / 5421875 : ℚ)
  unfold default_potential rho
  rw [hv_521]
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

theorem hv_2063 : (2063 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 688) (by norm_num) (by norm_num)

theorem bv_2063 : beta 2063 = (170624 / 171875 : ℚ) := by
  change default_potential rho 2063 = (170624 / 171875 : ℚ)
  unfold default_potential rho
  rw [hv_2063]
  norm_num

theorem hv_2777 : (2777 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 926) (by norm_num) (by norm_num)

theorem bv_2777 : beta 2777 = (229648 / 231375 : ℚ) := by
  change default_potential rho 2777 = (229648 / 231375 : ℚ)
  unfold default_potential rho
  rw [hv_2777]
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

theorem hv_5051 : (5051 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1684) (by norm_num) (by norm_num)

theorem bv_5051 : beta 5051 = (417632 / 420875 : ℚ) := by
  change default_potential rho 5051 = (417632 / 420875 : ℚ)
  unfold default_potential rho
  rw [hv_5051]
  norm_num

theorem hv_5843 : (5843 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 1948) (by norm_num) (by norm_num)

theorem bv_5843 : beta 5843 = (483104 / 486875 : ℚ) := by
  change default_potential rho 5843 = (483104 / 486875 : ℚ)
  unfold default_potential rho
  rw [hv_5843]
  norm_num

theorem hv_6791 : (6791 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 2264) (by norm_num) (by norm_num)

theorem bv_6791 : beta 6791 = (561472 / 565875 : ℚ) := by
  change default_potential rho 6791 = (561472 / 565875 : ℚ)
  unfold default_potential rho
  rw [hv_6791]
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

theorem hv_10103 : (10103 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 3368) (by norm_num) (by norm_num)

theorem bv_10103 : beta 10103 = (835264 / 841875 : ℚ) := by
  change default_potential rho 10103 = (835264 / 841875 : ℚ)
  unfold default_potential rho
  rw [hv_10103]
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

theorem hv_40751 : (40751 + 1).factorization 3 = 2 := by
  exact v3_eq_of_mul (u := 4528) (by norm_num) (by norm_num)

theorem bv_40751 : beta 40751 = (417735168 / 424484375 : ℚ) := by
  change default_potential rho 40751 = (417735168 / 424484375 : ℚ)
  unfold default_potential rho
  rw [hv_40751]
  norm_num

theorem hv_48767 : (48767 + 1).factorization 3 = 1 := by
  exact v3_eq_of_mul (u := 16256) (by norm_num) (by norm_num)

theorem bv_48767 : beta 48767 = (4031488 / 4063875 : ℚ) := by
  change default_potential rho 48767 = (4031488 / 4063875 : ℚ)
  unfold default_potential rho
  rw [hv_48767]
  norm_num

theorem hv_91691 : (91691 + 1).factorization 3 = 4 := by
  exact v3_eq_of_mul (u := 1132) (by norm_num) (by norm_num)

theorem bv_91691 : beta 91691 = (14451965872128 / 14923583984375 : ℚ) := by
  change default_potential rho 91691 = (14451965872128 / 14923583984375 : ℚ)
  unfold default_potential rho
  rw [hv_91691]
  norm_num

theorem bounds {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, weighted_factor rho p ≤ beta p ∧
      beta p ≤ default_potential rho p := by
  intro p hp
  by_cases h_47 : p = 47
  · subst p
    exact False.elim (ctx.absent 47 hp (by decide))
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
  by_cases h_127 : p = 127
  · subst p
    rw [wv_127, bv_127]
    unfold default_potential rho
    rw [hv_127]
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
  by_cases h_421 : p = 421
  · subst p
    rw [wv_421, bv_421]
    unfold default_potential rho
    rw [hv_421]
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
  have hdefault : beta p = default_potential rho p := by
    simp only [beta, if_neg h_47, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_53, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_211, if_neg h_283, if_neg h_421, if_neg h_463, if_neg h_487]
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

def edge_29 : List (ℕ × ℕ × ℕ) := [
  (1, 3, 0), (1, 5, 0), (0, 173, 0), (1, 3, 0), (1, 17, 0), (0, 347, 0), (1, 3, 0), (0, 463, 0),
  (0, 521, 0), (1, 3, 0), (1, 7, 0), (1, 5, 0), (1, 3, 0), (4, 7, 0), (1, 11, 0)
]

set_option maxRecDepth 4096 in
theorem edge_29_length : edge_29.length = 15 := by rfl

set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173, 347, 463, 521] forbid core noSupplier tokens edge_29 = true := by
  apply allEdgeWitnesses_of_linear 29 [173, 347, 463, 521] forbid core noSupplier tokens edge_29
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

theorem step {R : Finset ℕ}
    (ctx : CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R, ∀ c ∈ R, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p + 1 → c ≤ q) →
      weighted_factor rho c * beta p ≤ beta c := by
  intro p hp c hc hdiv hleast
  by_cases h_47 : c = 47
  · subst c
    exact False.elim (ctx.absent 47 hc (by decide))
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
    · have hcut : 913 ≤ p := by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut := 913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29, bv_29]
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
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta, if_neg h_47, if_neg h_5, if_neg h_11, if_neg h_23, if_neg h_29, if_neg h_31, if_neg h_43, if_neg h_53, if_neg h_61, if_neg h_71, if_neg h_127, if_neg h_211, if_neg h_283, if_neg h_421, if_neg h_463, if_neg h_487]

end E11Forest.Case_donor29_missing_47
