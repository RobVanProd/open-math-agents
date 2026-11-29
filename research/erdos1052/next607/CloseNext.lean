import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- Assemble DependenciesNext and TailsNext before this component. -/
namespace OMA.Rob257Next607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.Rob257Next607.AncestorHelpers

/-- Close the actual balance with the new complete leaf bound. -/
theorem close_next257 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 32 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x)
    (hnum : (1 + 1 / (2 : ℚ) ^ 24) * ((1 + 257 ^ 32) / (257 ^ 32)) *
      (β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        tailConstant) < 2) : False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hβ0 : ∀ x ∈ L, 0 ≤ β x := by
    intro x hx
    exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (x : ℚ)).trans (hBd x (hLP hx)).1
  let W : ℚ :=
    β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 * tailConstant
  have hbound : ∏ x ∈ L, β x ≤ W :=
    leaf_product_bound_next257 β (fun x hx => hP x (hLP hx)) hleaf
      (fun x hx => ⟨hβ0 x hx, (hBd x (hLP hx)).2⟩) h1
  refine table_close
    (KK := (((1 + 257 ^ e : ℕ) : ℚ) / ((257 ^ e : ℕ) : ℚ)))
    (KKb := (((1 + 257 ^ 32 : ℕ) : ℚ) / ((257 ^ 32 : ℕ) : ℚ)))
    (C := (1 : ℚ)) (Z := ∏ x ∈ L, β x) (Zb := W) hm ?_
    (by positivity) (kk_le (z := 257) (a := 257) (e := e) (b := 32)
      (by decide) (le_refl 257) he) (by norm_num)
    (Finset.prod_nonneg fun x hx => hβ0 x hx) hbound ?_
  · simpa only [one_mul] using hmain
  · norm_num [W] at hnum ⊢
    exact hnum

end OMA.Rob257Next607
