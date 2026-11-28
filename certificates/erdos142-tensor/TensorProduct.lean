import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Same-length no-carry products of progression-free sets

For k >= 3, m,n > 0, and b > 2*(m-1), the explicit product below gives
  r_k(m) * r_k(n) <= r_k(b*(n-1)+m).
Both alphabets are k-AP-free. Decreasing low-digit progressions are handled
by reversing their indices, rather than imposing a 3-AP-free hypothesis.

The local alias r is exactly the canonical definition of Erdos142.r at
Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
No answer placeholder is imported. No improved asymptotic or priority
claim is made for this standard no-carry construction.

The unchanged apFree_iff, exists_maximizer, and card_le_r helpers are from
@mucoucah's lower.R3 reduction, upstream commit
34b452fada8ed7cfc76cde31d4e97527a191e454.
The quotient/remainder and modular-divisibility argument adapts Deldor14's
related product, commit
be72a34b5211672f77062f30af15ef9b9d73ef20,
research/erdos142-parity/LocalGrowth.lean, uses a 3-AP-free low alphabet
and the larger span b*N. See MathematicalPlan.md for the exact comparison.

Remaining proof drafting: @RobVanProd with OpenAI Codex (GPT-6 Astra Pro).
Checked with Lean 4.33.1 at the pinned Formal Conjectures/Mathlib revisions.
The accompanying verification record gives the exact source digest and command.
-/

namespace Erdos142Tensor

noncomputable abbrev r := Set.IsAPOfLengthFree.maxCard

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- Zero consecutive second differences give a signed affine sequence. -/
lemma affine_of_midpoints {k : ℕ} (u : ℕ → ℕ)
    (hmid : ∀ i : ℕ, i + 2 < k → u i + u (i + 2) = 2 * u (i + 1)) :
    ∀ i < k, (u i : ℤ) = (u 0 : ℤ) + (i : ℤ) * ((u 1 : ℤ) - u 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst i
      simp
    by_cases h1 : i = 1
    · subst i
      simp only [Nat.cast_one, one_mul]
      omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
    have hp := ih j (by omega) (by omega)
    have hp' := ih (j + 1) (by omega) (by omega)
    have hm : (u j : ℤ) + (u (j + 2) : ℤ) = 2 * (u (j + 1) : ℤ) := by
      exact_mod_cast hmid j hi
    have hv : (u (j + 2) : ℤ) = 2 * (u (j + 1) : ℤ) - u j := by omega
    rw [hv, hp, hp']
    push_cast
    ring

/-- A signed affine sequence lying in a k-AP-free natural set is constant.
The negative-slope branch is reversed to obtain a positive-step progression. -/
lemma constant_of_midpoints {k : ℕ} (hk : 2 ≤ k) {A : Set ℕ}
    (hf : A.IsAPOfLengthFree k) (u : ℕ → ℕ)
    (hu : ∀ i < k, u i ∈ A)
    (hmid : ∀ i : ℕ, i + 2 < k → u i + u (i + 2) = 2 * u (i + 1)) :
    ∀ i < k, u i = u 0 := by
  have haff := affine_of_midpoints u hmid
  have hno := (apFree_iff (by omega : 1 < k)).mp hf
  have h10 : u 1 = u 0 := by
    by_contra hne
    by_cases hinc : u 0 < u 1
    · apply hno
      refine ⟨u 0, u 1 - u 0, by omega, ?_⟩
      intro i hi
      have hsub : ((u 1 - u 0 : ℕ) : ℤ) = (u 1 : ℤ) - u 0 := by omega
      have heq : ((u 0 + i * (u 1 - u 0) : ℕ) : ℤ) = (u i : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul]
        rw [hsub]
        exact (haff i hi).symm
      have heq' : u 0 + i * (u 1 - u 0) = u i := by exact_mod_cast heq
      rw [heq']
      exact hu i hi
    · have hdec : u 1 < u 0 := by omega
      apply hno
      refine ⟨u (k - 1), u 0 - u 1, by omega, ?_⟩
      intro i hi
      have hj : k - 1 - i < k := by omega
      have hsub : ((u 0 - u 1 : ℕ) : ℤ) = (u 0 : ℤ) - u 1 := by omega
      have hind : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
      have heq : ((u (k - 1) + i * (u 0 - u 1) : ℕ) : ℤ) =
          (u (k - 1 - i) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul]
        rw [hsub, haff (k - 1) (by omega), haff (k - 1 - i) hj, hind]
        ring
      have heq' : u (k - 1) + i * (u 0 - u 1) = u (k - 1 - i) := by
        exact_mod_cast heq
      rw [heq']
      exact hu _ hj
  intro i hi
  have h := haff i hi
  rw [h10, sub_self, mul_zero, add_zero] at h
  exact_mod_cast h

/-- Low coordinates from A and high coordinates from B, with one-based output. -/
def digitProduct (b : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A.product B).image (fun p => p.1 + b * (p.2 - 1))

/-- A no-carry product preserves k-AP-freeness in both coordinates. -/
theorem digitProduct_spec {k m n b : ℕ} (hk : 3 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hb : 2 * (m - 1) < b) (A B : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 m) (hB : B ⊆ Finset.Icc 1 n)
    (hfA : (A : Set ℕ).IsAPOfLengthFree k)
    (hfB : (B : Set ℕ).IsAPOfLengthFree k) :
    digitProduct b A B ⊆ Finset.Icc 1 (b * (n - 1) + m) ∧
      (digitProduct b A B).card = A.card * B.card ∧
      (digitProduct b A B : Set ℕ).IsAPOfLengthFree k := by
  have hbpos : 0 < b := by omega
  have hmb : m ≤ b := by omega
  let enc : ℕ × ℕ → ℕ := fun p => p.1 + b * (p.2 - 1)
  have decode {p : ℕ × ℕ} (hp : p ∈ A.product B) :
      (enc p - 1) % b + 1 = p.1 ∧ (enc p - 1) / b + 1 = p.2 := by
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp (hA hpA)
    obtain ⟨hc1, hcn⟩ := Finset.mem_Icc.mp (hB hpB)
    have hlow : p.1 - 1 < b := by omega
    have hsub : enc p - 1 = (p.1 - 1) + b * (p.2 - 1) := by
      dsimp [enc]
      omega
    have hmod : (enc p - 1) % b = p.1 - 1 := by
      rw [hsub, Nat.add_mod]
      simp [Nat.mod_eq_of_lt hlow]
    have hdiv : (enc p - 1) / b = p.2 - 1 := by
      rw [hsub, Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hlow]
      simp
    exact ⟨by omega, by omega⟩
  have info {z : ℕ} (hz : z ∈ digitProduct b A B) :
      1 ≤ z ∧ (z - 1) % b + 1 ∈ A ∧ (z - 1) / b + 1 ∈ B := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨hmod, hdiv⟩ := decode hp
    have ha1 := (Finset.mem_Icc.mp (hA hpA)).1
    exact ⟨by omega, hmod.symm ▸ hpA, hdiv.symm ▸ hpB⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp (hA hpA)
    obtain ⟨hc1, hcn⟩ := Finset.mem_Icc.mp (hB hpB)
    have hh : b * (p.2 - 1) ≤ b * (n - 1) :=
      Nat.mul_le_mul_left b (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hinj : Set.InjOn enc (A.product B : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      obtain ⟨hpm, hpd⟩ := decode hp
      obtain ⟨hqm, hqd⟩ := decode hq
      have hm' := congrArg (fun z : ℕ => (z - 1) % b + 1) heq
      have hd' := congrArg (fun z : ℕ => (z - 1) / b + 1) heq
      exact Prod.ext (hpm.symm.trans (hm'.trans hqm)) (hpd.symm.trans (hd'.trans hqd))
    exact (Finset.card_image_of_injOn hinj).trans (Finset.card_product A B)
  · apply (apFree_iff (by omega)).mpr
    rintro ⟨a, d, hd, hterms⟩
    have ha : 1 ≤ a := by simpa using (info (hterms 0 (by omega))).1
    let v : ℕ → ℕ := fun i => (a + i * d - 1) % b
    have hvA : ∀ i < k, v i + 1 ∈ A := fun i hi => (info (hterms i hi)).2.1
    have hvmid : ∀ i : ℕ, i + 2 < k →
        (v i + 1) + (v (i + 2) + 1) = 2 * (v (i + 1) + 1) := by
      intro i hi
      have hi0 := (Finset.mem_Icc.mp (hA (hvA i (by omega)))).2
      have hi1 := (Finset.mem_Icc.mp (hA (hvA (i + 1) (by omega)))).2
      have hi2 := (Finset.mem_Icc.mp (hA (hvA (i + 2) hi))).2
      have hc0 : v i ≡ a + i * d - 1 [MOD b] := Nat.mod_modEq _ _
      have hc1 : v (i + 1) ≡ a + (i + 1) * d - 1 [MOD b] := Nat.mod_modEq _ _
      have hc2 : v (i + 2) ≡ a + (i + 2) * d - 1 [MOD b] := Nat.mod_modEq _ _
      have hlinear : (a + i * d) + (a + (i + 2) * d) =
          (a + (i + 1) * d) + (a + (i + 1) * d) := by ring
      have heq : (a + i * d - 1) + (a + (i + 2) * d - 1) =
          (a + (i + 1) * d - 1) + (a + (i + 1) * d - 1) := by omega
      have hc : v i + v (i + 2) ≡ v (i + 1) + v (i + 1) [MOD b] :=
        (hc0.add hc2).trans (heq ▸ (hc1.add hc1).symm)
      have he := hc.eq_of_lt_of_lt (by omega) (by omega)
      omega
    have hconstant := constant_of_midpoints (by omega : 2 ≤ k) hfA
      (fun i => v i + 1) hvA hvmid
    have hfixed : v 1 = v 0 := Nat.add_right_cancel (hconstant 1 (by omega))
    have hdiv : b ∣ d := by
      have hc : (a - 1) + d ≡ (a - 1) + 0 [MOD b] := by
        change ((a - 1) + d) % b = ((a - 1) + 0) % b
        rw [show a - 1 + d = a + d - 1 by omega, Nat.add_zero]
        simpa only [v, Nat.one_mul, Nat.zero_mul, Nat.add_zero] using hfixed
      exact Nat.modEq_zero_iff_dvd.mp (hc.add_left_cancel' (a - 1))
    obtain ⟨e, rfl⟩ := hdiv
    apply (apFree_iff (by omega : 1 < k)).mp hfB
    refine ⟨(a - 1) / b + 1, e, ?_, ?_⟩
    · by_contra! he
      have he0 : e = 0 := by omega
      simp [he0] at hd
    · intro i hi
      change (a - 1) / b + 1 + i * e ∈ B
      have hmem := (info (hterms i hi)).2.2
      have hid : a + i * (b * e) - 1 = a - 1 + b * (i * e) := by
        rw [show i * (b * e) = b * (i * e) by ring]
        omega
      rw [hid, Nat.add_mul_div_left _ _ hbpos] at hmem
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem

/-- The canonical extremal product inequality, retaining the actual enclosing span. -/
theorem maxCard_product_base {k m n b : ℕ} (hk : 3 ≤ k) (hm : 0 < m) (hn : 0 < n)
    (hb : 2 * (m - 1) < b) :
    r k m * r k n ≤ r k (b * (n - 1) + m) := by
  obtain ⟨A, hA, hfA, hcA⟩ := exists_maximizer (by omega : 1 < k) m
  obtain ⟨B, hB, hfB, hcB⟩ := exists_maximizer (by omega : 1 < k) n
  obtain ⟨hsub, hcard, hfree⟩ := digitProduct_spec hk hm hn hb A B hA hB hfA hfB
  rw [hcA, hcB, ← hcard]
  exact card_le_r hsub hfree

/-- A same-k product with the minimal uniform no-carry base 2m-1. -/
theorem maxCard_product {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m) (hn : 0 < n) :
    Set.IsAPOfLengthFree.maxCard k m * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k ((2 * m - 1) * (n - 1) + m) :=
  maxCard_product_base hk hm hn (by omega)

/-- A concrete six-element 4-AP-free seed. -/
def seed4 : Finset ℕ := {1, 2, 4, 5, 7, 8}

lemma seed4_subset : seed4 ⊆ Finset.Icc 1 8 := by decide

lemma seed4_card : seed4.card = 6 := by decide

lemma seed4_free : (seed4 : Set ℕ).IsAPOfLengthFree 4 := by
  apply (apFree_iff (by decide)).mpr
  rintro ⟨a, d, hd, ht⟩
  have h0 := ht 0 (by decide)
  have h1 := ht 1 (by decide)
  have h2 := ht 2 (by decide)
  have h3 := ht 3 (by decide)
  have ha : a ∈ Finset.Icc 1 8 := seed4_subset (by simpa using h0)
  have hend : a + 3 * d ∈ Finset.Icc 1 8 := seed4_subset h3
  obtain ⟨ha1, ha8⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hlast1, hlast8⟩ := Finset.mem_Icc.mp hend
  have hd2 : d ≤ 2 := by omega
  interval_cases a <;> interval_cases d <;> norm_num [seed4] at *

/-- Thirty-six explicit points in [1,113] with no nonconstant 4-AP. -/
theorem seed4_product_spec :
    digitProduct 15 seed4 seed4 ⊆ Finset.Icc 1 113 ∧
      (digitProduct 15 seed4 seed4).card = 36 ∧
      (digitProduct 15 seed4 seed4 : Set ℕ).IsAPOfLengthFree 4 := by
  have h := digitProduct_spec (k := 4) (m := 8) (n := 8) (b := 15)
    (by decide) (by decide) (by decide) (by decide)
    seed4 seed4 seed4_subset seed4_subset seed4_free seed4_free
  simpa only [Nat.cast_ofNat, seed4_card, show 15 * (8 - 1) + 8 = 113 by decide,
    show 6 * 6 = 36 by decide] using h

theorem thirty_six_le_maxCard_four_113 :
    36 ≤ Set.IsAPOfLengthFree.maxCard 4 113 := by
  have h := card_le_r seed4_product_spec.1 seed4_product_spec.2.2
  rwa [seed4_product_spec.2.1] at h

end Erdos142Tensor

#print axioms Erdos142Tensor.constant_of_midpoints
#print axioms Erdos142Tensor.digitProduct_spec
#print axioms Erdos142Tensor.maxCard_product
#print axioms Erdos142Tensor.seed4_product_spec
#print axioms Erdos142Tensor.thirty_six_le_maxCard_four_113
