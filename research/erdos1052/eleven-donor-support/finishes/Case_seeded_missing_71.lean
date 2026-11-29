import E11Common

/- Completion of the finite potential certificate for seeded_missing_71.
The complete companion Case_seeded_missing_71 source precedes this component
in the local check and in the final one-file proof. -/

namespace E11Forest.Case_seeded_missing_71

open Finset

def mandatoryRoots : Finset ℕ := {5, 11, 23, 47}
def optionalRoots : Finset ℕ := {191}
def rootExceptions : Finset ℕ := {5, 11, 23, 47, 53, 71, 191}

theorem optional_roots_diff : optionalRoots \ mandatoryRoots = optionalRoots := by decide

theorem core_budget_spent : 3 ^ spent ∣ ∏ q ∈ core.toFinset, (q + 1) := by
  decide

theorem budget_partition : spent + tokens = 7 := by decide

theorem mandatory_roots_in_core : mandatoryRoots ⊆ core.toFinset := by decide

theorem mandatory_roots_three : ∀ p ∈ mandatoryRoots, 3 ∣ p + 1 := by decide

theorem mandatory_roots_smooth : ∀ p ∈ mandatoryRoots,
    ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3 := by
  intro p hp
  simp only [mandatoryRoots, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact smooth_of_two_three (a := 1) (b := 1) (by norm_num)
  · exact smooth_of_two_three (a := 2) (b := 1) (by norm_num)
  · exact smooth_of_two_three (a := 3) (b := 1) (by norm_num)
  · exact smooth_of_two_three (a := 4) (b := 1) (by norm_num)

theorem optional_roots_ge_one : ∀ p ∈ optionalRoots \ mandatoryRoots, 1 ≤ beta p := by
  intro p hp
  have hpF := (mem_sdiff.mp hp).1
  simp only [optionalRoots, mem_singleton] at hpF
  rcases hpF with rfl
  · norm_num [bv_191]

theorem exceptional_root_le_one : ∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1 := by
  intro p hp hpG hpF
  simp only [rootExceptions, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · norm_num [bv_53]
  · norm_num [bv_71]
  · exact False.elim (hpF (by decide))

theorem root_cap :
    (∏ p ∈ mandatoryRoots, beta p) * (∏ p ∈ optionalRoots \ mandatoryRoots, beta p) *
      beta 31 * beta 127 * beta 8191 * (32768 / 32767) <
        (1601 / 1000 : ℚ) * rho ^ 7 := by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots, optionalRoots, rho, bv_5, bv_11, bv_23, bv_31, bv_47, bv_127, bv_191, bv_8191]

theorem contradiction : NumericalCase seedForbid core noSupplier := by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0 : CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx : CaseContext R forbid core noSupplier tokens := extend_context ctx0
  have h7 : 7 ∉ R := hforbid 7 (by decide)
  have h17 : 17 ∉ R := hforbid 17 (by decide)
  have hmajor : ∀ p ∈ R, weighted_factor rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper : ∀ p ∈ R, beta p ≤ default_potential rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR : mandatoryRoots ⊆ R := by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint : Disjoint R forbid.toFinset := by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault : ∀ p ∈ R, 3 ∣ p + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →
      p ∉ rootExceptions → default_potential rho p ≤ 1 := by
    intro p hp hp3 hleaf hpE
    exact three_root_default_199_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree : ∀ p ∈ R, 3 ∣ p + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c = 3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1 := by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G := mandatoryRoots) (F3 := optionalRoots) (E := rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap

end E11Forest.Case_seeded_missing_71
