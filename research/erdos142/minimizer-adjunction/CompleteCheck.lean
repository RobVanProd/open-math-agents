import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib


namespace Erdos142Adjunction

/-- The two extrapolations of a pair cannot both lie in a four-term-free set.
This is the pair-completion observation in desk note 264089. -/
theorem no_two_extrapolations {A : Finset ℕ} {u v l r : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v)
    (hl : l ∈ A) (hr : r ∈ A)
    (hleft : l + v = 2 * u) (hright : 2 * v = u + r) : False := by
  have hlu : l < u := by omega
  have hvr : v < r := by omega
  have hcard : ENat.card ({l, u, v, r} : Set ℕ) = 4 := by
    simp [show l ≠ u by omega, show l ≠ v by omega, show l ≠ r by omega,
      show u ≠ v by omega, show u ≠ r by omega, show v ≠ r by omega]
  have hap : ({l, u, v, r} : Set ℕ).IsAPOfLength 4 := by
    refine ⟨l, u - l, hcard, ?_⟩
    ext x
    constructor
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by norm_num, by simp⟩
      · refine ⟨1, by norm_num, ?_⟩
        simp only [one_nsmul]
        omega
      · refine ⟨2, by norm_num, ?_⟩
        simp only [nsmul_eq_mul]
        omega
      · refine ⟨3, by norm_num, ?_⟩
        simp only [nsmul_eq_mul]
        omega
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < 4 := by exact_mod_cast hi
      interval_cases i <;> simp only [nsmul_eq_mul, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> omega
  have hbad := hfree {l, u, v, r} (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hl
    · exact hu
    · exact hv
    · exact hr) hap
  norm_num at hbad

/-- A pair in a four-term-free set has at most two third-point completions
to a nontrivial three-term progression. The equations encode midpoint,
left extrapolation, and right extrapolation without truncated subtraction. -/
theorem pair_completion_card_le_two {A : Finset ℕ} {u v : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    (A.filter (fun z => z ≠ u ∧ z ≠ v ∧
      (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z))).card ≤ 2 := by
  classical
  by_cases hleft : ∃ l ∈ A, l + v = 2 * u
  · obtain ⟨l, hl, heq⟩ := hleft
    have hsub : A.filter (fun z => z ≠ u ∧ z ≠ v ∧
        (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z)) ⊆
        {(u + v) / 2, l} := by
      intro z hz
      obtain ⟨hzA, _, _, hmid | hlow | hhigh⟩ := Finset.mem_filter.mp hz
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        omega
      · exact (no_two_extrapolations hfree hu hv huv hl hzA heq hhigh).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : A.filter (fun z => z ≠ u ∧ z ≠ v ∧
        (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z)) ⊆
        {(u + v) / 2, 2 * v - u} := by
      intro z hz
      obtain ⟨hzA, _, _, hmid | hlow | hhigh⟩ := Finset.mem_filter.mp hz
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        omega
      · exact (hleft ⟨z, hzA, hlow⟩).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

end Erdos142Adjunction


/-!
Arithmetic for the finite minimizer adjunction argument on Erdos 142.

The ordinary argument is due to thematthewdunlop-cpu, desk note 264089.
These lemmas formalize its insertion and final assembly calculations over Nat.
They do not prove the registered H2 or its missing independent-set bound.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

/-- Adding a vertex to a positive-size minimizer forces this strict degree bound. -/
theorem insertion_degree_bound (s e d : ℕ) (hs : 0 < s)
    (hmin : (s + e) * (s + 1) ^ 3 ≤ (s + 1 + e + d) * s ^ 3) :
    2 * s + 3 * e < s * d := by
  have hrest : 0 < 3 * s ^ 2 + 3 * s * e + s + e := by positivity
  have hexpanded :
      (s + 1 + e) * s ^ 3 +
          (s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e)) ≤
        (s + 1 + e) * s ^ 3 + s ^ 3 * d := by
    calc
      _ = (s + e) * (s + 1) ^ 3 := by ring
      _ ≤ (s + 1 + e + d) * s ^ 3 := hmin
      _ = _ := by ring
  have hreduced :
      s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e) ≤
        s ^ 3 * d := Nat.le_of_add_le_add_left hexpanded
  have hscaled : s ^ 2 * (2 * s + 3 * e) < s ^ 2 * (s * d) := by
    calc
      _ < s ^ 2 * (2 * s + 3 * e) + (3 * s ^ 2 + 3 * s * e + s + e) :=
        Nat.lt_add_of_pos_right hrest
      _ ≤ s ^ 3 * d := hreduced
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-- Convert the pair-completion budget into the cubic bound used by the sum. -/
theorem pair_budget_capacity (s e D : ℕ) (hs : 0 < s)
    (hbudget : 3 * e + D ≤ s * (s - 1)) :
    s * (2 * s + 3 * e + D) ≤ s ^ 3 + s ^ 2 := by
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
  have hmul : s * (s - 1) + s = s * s := by
    calc
      _ = s * (s - 1 + 1) := by ring
      _ = _ := by rw [hs1]
  have hlinear : 2 * s + 3 * e + D ≤ s * s + s := by omega
  calc
    _ ≤ s * (s * s + s) := Nat.mul_le_mul_left s hlinear
    _ = _ := by ring

/-- Split the desired total into the contribution on S and on its complement. -/
theorem adjunction_total_identity (a s e : ℕ) (hsa : s ≤ a) :
    3 * a * e + 2 * a * s =
      s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) := by
  have ha : s + (a - s) = a := by omega
  calc
    _ = a * (2 * s + 3 * e) := by ring
    _ = (s + (a - s)) * (2 * s + 3 * e) := by rw [ha]
    _ = _ := by ring

/-- Weak final bound, including the empty-complement case a = s. -/
theorem adjunction_bound (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) ≤ s * D) :
    3 * a * e + 2 * a * s ≤ s ^ 3 + s ^ 2 := by
  calc
    _ = s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) :=
      adjunction_total_identity a s e hsa
    _ ≤ s * (2 * s + 3 * e) + s * D :=
      Nat.add_le_add_left haggregate _
    _ = s * (2 * s + 3 * e + D) := by ring
    _ ≤ s ^ 3 + s ^ 2 := pair_budget_capacity s e D hs hbudget

/-- Strict aggregate input propagates to a strict final bound. -/
theorem adjunction_strict_bound (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) < s * D) :
    3 * a * e + 2 * a * s < s ^ 3 + s ^ 2 := by
  calc
    _ = s * (2 * s + 3 * e) + (a - s) * (2 * s + 3 * e) :=
      adjunction_total_identity a s e hsa
    _ < s * (2 * s + 3 * e) + s * D :=
      Nat.add_lt_add_left haggregate _
    _ = s * (2 * s + 3 * e + D) := by ring
    _ ≤ s ^ 3 + s ^ 2 := pair_budget_capacity s e D hs hbudget

/-- Package the weak conclusion and strictness for a proper ambient extension. -/
theorem adjunction_bound_and_strict (a s e D : ℕ) (hs : 0 < s) (hsa : s ≤ a)
    (hbudget : 3 * e + D ≤ s * (s - 1))
    (haggregate : (a - s) * (2 * s + 3 * e) ≤ s * D)
    (hstrict : s < a → (a - s) * (2 * s + 3 * e) < s * D) :
    (3 * a * e + 2 * a * s ≤ s ^ 3 + s ^ 2) ∧
      (s < a → 3 * a * e + 2 * a * s < s ^ 3 + s ^ 2) := by
  exact ⟨adjunction_bound a s e D hs hsa hbudget haggregate,
    fun hsa' => adjunction_strict_bound a s e D hs hsa hbudget (hstrict hsa')⟩

end Erdos142Adjunction


/-!
Finite incidence counting for the adjunction argument in Erdos 142.
The pair-completion observation and its use are from desk note 264089 by
thematthewdunlop-cpu. This file proves the abstract three-uniform counting
step, with no assumptions about an ordering or arithmetic progressions.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

open Finset

variable {α : Type*} [DecidableEq α]

/-- The edges of E entirely contained in S. -/
def internalEdges (E : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  E.filter (fun e => e ⊆ S)

/-- The edges made internal by adjoining y to S. -/
def newEdges (E : Finset (Finset α)) (S : Finset α) (y : α) : Finset (Finset α) :=
  internalEdges E (insert y S) \ internalEdges E S

@[simp] theorem mem_internalEdges {E : Finset (Finset α)} {S e : Finset α} :
    e ∈ internalEdges E S ↔ e ∈ E ∧ e ⊆ S := by
  simp [internalEdges]

@[simp] theorem mem_newEdges {E : Finset (Finset α)} {S e : Finset α} {y : α} :
    e ∈ newEdges E S y ↔ e ∈ E ∧ e ⊆ insert y S ∧ ¬ e ⊆ S := by
  simp only [newEdges, mem_sdiff, mem_internalEdges]
  tauto

private theorem newEdges_eq_filter (E : Finset (Finset α)) (S : Finset α) (y : α) :
    newEdges E S y = E.filter (fun e => e ⊆ insert y S ∧ ¬ e ⊆ S) := by
  ext e
  simp

private theorem pair_filter_eq (S e : Finset α) :
    (S.powersetCard 2).filter (fun p => p ⊆ e) = (e ∩ S).powersetCard 2 := by
  ext p
  simp only [mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

/-- One triple contributes three incidences when internal, one when it is
completed by an outside vertex, and no less than zero otherwise. -/
private theorem edge_incidence_le (A S e : Finset α) (he : e.card = 3) :
    (if e ⊆ S then 3 else 0) +
        ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card ≤
      ((S.powersetCard 2).filter (fun p => p ⊆ e)).card := by
  rw [pair_filter_eq, card_powersetCard]
  by_cases hin : e ⊆ S
  · have hi : e ∩ S = e := inter_eq_left.mpr hin
    simp [hin, hi, he]
  · obtain ⟨x, hxe, hxs⟩ := Finset.not_subset.mp hin
    have hc : ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card ≤ 1 := by
      calc
        _ ≤ ({x} : Finset α).card := card_le_card (by
          intro y hy
          have hxy : x = y := (mem_insert.mp ((mem_filter.mp hy).2.1 hxe)).resolve_right hxs
          simpa only [mem_singleton] using hxy.symm)
        _ = 1 := card_singleton x
    simp only [if_neg hin, zero_add]
    by_cases hn : ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).Nonempty
    · obtain ⟨y, hy⟩ := hn
      have hed : e \ S ⊆ {y} := by
        intro z hz
        have hz' := mem_sdiff.mp hz
        have hzy : z = y :=
          (mem_insert.mp ((mem_filter.mp hy).2.1 hz'.1)).resolve_right hz'.2
        exact mem_singleton.mpr hzy
      have hdc : (e \ S).card ≤ 1 := by
        simpa only [card_singleton] using card_le_card hed
      have hdp : 0 < (e \ S).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxe, hxs⟩⟩
      have hsum := card_sdiff_add_card_inter e S
      have hi : (e ∩ S).card = 2 := by omega
      simpa [hi] using hc
    · have hz : (A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S) = ∅ :=
        not_nonempty_iff_eq_empty.mp hn
      simp [hz]

/-- Double counting pair-edge incidences bounds the internal triples together
with all triples completed by a single vertex outside S. -/
theorem incidence_budget (E : Finset (Finset α)) (A S : Finset α)
    (_hS : S ⊆ A)
    (hE : ∀ e ∈ E, e ⊆ A ∧ e.card = 3)
    (hpair : ∀ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card ≤ 2) :
    3 * (internalEdges E S).card + ∑ y ∈ A \ S, (newEdges E S y).card ≤
      S.card * (S.card - 1) := by
  have hnew (y : α) : (newEdges E S y).card =
      ∑ e ∈ E, if e ⊆ insert y S ∧ ¬ e ⊆ S then 1 else 0 := by
    rw [newEdges_eq_filter, card_filter]
  have hint : 3 * (internalEdges E S).card =
      ∑ e ∈ E, if e ⊆ S then 3 else 0 := by
    rw [internalEdges, card_filter, mul_sum]
    apply sum_congr rfl
    intro e _
    split_ifs <;> simp
  have hcount :
      3 * (internalEdges E S).card + ∑ y ∈ A \ S, (newEdges E S y).card =
        ∑ e ∈ E, ((if e ⊆ S then 3 else 0) +
          ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card) := by
    rw [hint]
    simp_rw [hnew]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [card_filter]
  have hswap :
      (∑ e ∈ E, ((S.powersetCard 2).filter (fun p => p ⊆ e)).card) =
        ∑ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card := by
    simp_rw [card_filter]
    exact sum_comm
  calc
    _ = ∑ e ∈ E, ((if e ⊆ S then 3 else 0) +
          ((A \ S).filter (fun y => e ⊆ insert y S ∧ ¬ e ⊆ S)).card) := hcount
    _ ≤ ∑ e ∈ E, ((S.powersetCard 2).filter (fun p => p ⊆ e)).card :=
      sum_le_sum (fun e he => edge_incidence_le A S e (hE e he).2)
    _ = ∑ p ∈ S.powersetCard 2, (E.filter (fun e => p ⊆ e)).card := hswap
    _ ≤ ∑ _p ∈ S.powersetCard 2, 2 := sum_le_sum hpair
    _ = S.card.choose 2 * 2 := by simp
    _ ≤ S.card * (S.card - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_le_self _ _

end Erdos142Adjunction


namespace Erdos142Adjunction

open Finset

def progressions (N : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ Icc 1 N).filter (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)

def tripleVertices (w : ℕ × ℕ) : Finset ℕ :=
  {w.1, w.1 + w.2, w.1 + 2 * w.2}

def apEdges (N : ℕ) (A : Finset ℕ) : Finset (Finset ℕ) :=
  (progressions N A).image tripleVertices

theorem mem_progressions {N : ℕ} {U : Finset ℕ} {w : ℕ × ℕ} :
    w ∈ progressions N U ↔
      w.1 ∈ U ∧ 1 ≤ w.2 ∧ w.2 ≤ N ∧
        w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U := by
  simp only [progressions, mem_filter, mem_product, mem_Icc]
  tauto

theorem tripleVertices_subset_iff {w : ℕ × ℕ} {U : Finset ℕ} :
    tripleVertices w ⊆ U ↔
      w.1 ∈ U ∧ w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U := by
  simp only [tripleVertices, insert_subset_iff, singleton_subset_iff]

theorem tripleVertices_card {w : ℕ × ℕ} (h : 0 < w.2) :
    (tripleVertices w).card = 3 := by
  have h01 : w.1 ≠ w.1 + w.2 := by omega
  have h02 : w.1 ≠ w.1 + 2 * w.2 := by omega
  have h12 : w.1 + w.2 ≠ w.1 + 2 * w.2 := by omega
  have h0 : w.1 ∉ ({w.1 + w.2, w.1 + 2 * w.2} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, h01, h02, or_self, not_false_eq_true]
  have h1 : w.1 + w.2 ∉ ({w.1 + 2 * w.2} : Finset ℕ) := by
    simpa only [mem_singleton] using h12
  rw [tripleVertices, card_insert_of_notMem h0, card_insert_of_notMem h1, card_singleton]

theorem tripleVertices_injective {w v : ℕ × ℕ}
    (hw : 0 < w.2) (hv : 0 < v.2)
    (h : tripleVertices w = tripleVertices v) : w = v := by
  have hw0 : w.1 ∈ tripleVertices v := by rw [← h]; simp [tripleVertices]
  have hv0 : v.1 ∈ tripleVertices w := by rw [h]; simp [tripleVertices]
  have hw2 : w.1 + 2 * w.2 ∈ tripleVertices v := by rw [← h]; simp [tripleVertices]
  have hv2 : v.1 + 2 * v.2 ∈ tripleVertices w := by rw [h]; simp [tripleVertices]
  simp only [tripleVertices, mem_insert, mem_singleton] at hw0 hv0 hw2 hv2
  apply Prod.ext <;> omega

theorem apEdges_card (N : ℕ) (A : Finset ℕ) :
    (apEdges N A).card = (progressions N A).card := by
  apply card_image_of_injOn
  intro w hw v hv h
  exact tripleVertices_injective (by have := (mem_progressions.mp hw).2.1; omega)
    (by have := (mem_progressions.mp hv).2.1; omega) h

theorem apEdges_spec {N : ℕ} {A e : Finset ℕ} (he : e ∈ apEdges N A) :
    e ⊆ A ∧ e.card = 3 := by
  obtain ⟨w, hw, rfl⟩ := mem_image.mp he
  obtain ⟨h0, h1, hN, hm, hl⟩ := mem_progressions.mp hw
  exact ⟨tripleVertices_subset_iff.mpr ⟨h0, hm, hl⟩,
    tripleVertices_card (by omega)⟩

theorem progressions_mono {N : ℕ} {U V : Finset ℕ} (h : U ⊆ V) :
    progressions N U ⊆ progressions N V := by
  intro w hw
  obtain ⟨h0, h1, hN, hm, hl⟩ := mem_progressions.mp hw
  exact mem_progressions.mpr ⟨h h0, h1, hN, h hm, h hl⟩

theorem apEdges_filter (N : ℕ) {A U : Finset ℕ} (h : U ⊆ A) :
    (apEdges N A).filter (fun e => e ⊆ U) = apEdges N U := by
  ext e
  constructor
  · intro he
    obtain ⟨he, heU⟩ := mem_filter.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    obtain ⟨h0, hm, hl⟩ := tripleVertices_subset_iff.mp heU
    have hw' := mem_progressions.mp hw
    exact mem_image.mpr ⟨w, mem_progressions.mpr
      ⟨h0, hw'.2.1, hw'.2.2.1, hm, hl⟩, rfl⟩
  · intro he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    have hw' := mem_progressions.mp hw
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w, progressions_mono h hw, rfl⟩,
      tripleVertices_subset_iff.mpr ⟨hw'.1, hw'.2.2.2.1, hw'.2.2.2.2⟩⟩

theorem triple_completion {w : ℕ × ℕ} {u v : ℕ}
    (hw : 0 < w.2) (huv : u < v)
    (hu : u ∈ tripleVertices w) (hv : v ∈ tripleVertices w) :
    ∃ z : ℕ, z ≠ u ∧ z ≠ v ∧ z ∈ tripleVertices w ∧
      tripleVertices w = {u, v, z} ∧
      (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z) := by
  simp only [tripleVertices, mem_insert, mem_singleton] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  all_goals try omega
  · refine ⟨w.1 + 2 * w.2, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · subst u v
      rfl
    · omega
  · refine ⟨w.1 + w.2, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · ext x
      simp only [tripleVertices, mem_insert, mem_singleton]
      omega
    · omega
  · refine ⟨w.1, by omega, by omega, by simp [tripleVertices], ?_, ?_⟩
    · ext x
      simp only [tripleVertices, mem_insert, mem_singleton]
      omega
    · omega

theorem sum_triple_sub {u v z : ℕ} (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    (∑ x ∈ ({u, v, z} : Finset ℕ), x) - u - v = z := by
  have hu : u ≠ z := Ne.symm hzu
  have hv : v ≠ z := Ne.symm hzv
  simp only [sum_insert, mem_insert, mem_singleton, huv, hu, hv,
    false_or, not_false_eq_true, sum_singleton]
  omega

end Erdos142Adjunction


namespace Erdos142Adjunction

open Finset

theorem apEdges_pair_cap_ordered (N : ℕ) {A : Finset ℕ} {u v : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4)
    (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    ((apEdges N A).filter (fun e => ({u, v} : Finset ℕ) ⊆ e)).card ≤ 2 := by
  classical
  let F := (apEdges N A).filter (fun e => ({u, v} : Finset ℕ) ⊆ e)
  let C := A.filter (fun z => z ≠ u ∧ z ≠ v ∧
    (2 * z = u + v ∨ z + v = 2 * u ∨ 2 * v = u + z))
  let third := fun e : Finset ℕ => (∑ x ∈ e, x) - u - v
  have identify (e : Finset ℕ) (he : e ∈ F) :
      ∃ z ∈ C, e = {u, v, z} ∧ third e = z := by
    obtain ⟨heA, hpair⟩ := mem_filter.mp he
    have heSub := (apEdges_spec heA).1
    obtain ⟨w, hw, rfl⟩ := mem_image.mp heA
    obtain ⟨z, hzu, hzv, hz, heq, hrel⟩ := triple_completion
      (by have := (mem_progressions.mp hw).2.1; omega) huv
      (hpair (by simp)) (hpair (by simp))
    refine ⟨z, mem_filter.mpr ⟨heSub hz, hzu, hzv, hrel⟩, heq, ?_⟩
    dsimp [third]
    rw [heq]
    exact sum_triple_sub (by omega) hzu hzv
  have hcard : F.card ≤ C.card := by
    apply card_le_card_of_injOn third
    · intro e he
      obtain ⟨z, hz, _, hez⟩ := identify e he
      change third e ∈ C
      rw [hez]
      exact hz
    · intro e he f hf h
      obtain ⟨z, _, hez, htz⟩ := identify e he
      obtain ⟨w, _, hfw, htw⟩ := identify f hf
      have hzw : z = w := by rw [← htz, ← htw]; exact h
      rw [hez, hfw, hzw]
  exact hcard.trans (pair_completion_card_le_two hfree hu hv huv)

theorem apEdges_pair_cap (N : ℕ) {A S p : Finset ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hS : S ⊆ A)
    (hp : p ∈ S.powersetCard 2) :
    ((apEdges N A).filter (fun e => p ⊆ e)).card ≤ 2 := by
  obtain ⟨hpS, hpcard⟩ := mem_powersetCard.mp hp
  obtain ⟨u, v, huv, hp⟩ := card_eq_two.mp hpcard
  have hu : u ∈ A := hS (hpS (by rw [hp]; simp))
  have hv : v ∈ A := hS (hpS (by rw [hp]; simp))
  rcases Nat.lt_or_gt_of_ne huv with huv | hvu
  · rw [hp]
    exact apEdges_pair_cap_ordered N hfree hu hv huv
  · have hp' : p = {v, u} := by rw [hp]; exact pair_comm u v
    rw [hp']
    exact apEdges_pair_cap_ordered N hfree hv hu hvu

end Erdos142Adjunction


/-!
Generic finite minimizer assembly for the adjunction argument in Erdos 142.
This source part follows Arithmetic.lean and Incidence.lean in the full harness.
The ordinary argument is due to thematthewdunlop-cpu, desk note 264089.
Written for RobVanProd by codex / GPT-6 Astra Pro.
-/

namespace Erdos142Adjunction

open Finset

variable {α : Type*} [DecidableEq α]

/-- Adjoining a vertex splits the internal edges into old edges and new edges. -/
theorem card_internalEdges_insert (E : Finset (Finset α)) (S : Finset α) (y : α) :
    (internalEdges E (insert y S)).card =
      (internalEdges E S).card + (newEdges E S y).card := by
  have hsub : internalEdges E S ⊆ internalEdges E (insert y S) := by
    intro e he
    obtain ⟨heE, heS⟩ := mem_internalEdges.mp he
    exact mem_internalEdges.mpr ⟨heE, heS.trans (subset_insert y S)⟩
  have hcount := card_sdiff_add_card_eq_card hsub
  change (newEdges E S y).card + (internalEdges E S).card =
    (internalEdges E (insert y S)).card at hcount
  omega

/-- An insertion-minimizing nonempty set satisfies the adjunction bound whenever
the pair-incidence budget is available. The bound is strict for a larger ambient
set. No assumptions on edge cardinalities or pair multiplicities are needed here;
those belong to the separate proof of the supplied budget. -/
theorem generic_minimizer_adjunction
    (E : Finset (Finset α)) (A S : Finset α)
    (hS : S ⊆ A) (hne : S.Nonempty)
    (hbudget : 3 * (internalEdges E S).card +
        ∑ y ∈ A \ S, (newEdges E S y).card ≤ S.card * (S.card - 1))
    (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (internalEdges E S).card) * T.card ^ 3 ≤
        (T.card + (internalEdges E T).card) * S.card ^ 3) :
    (3 * A.card * (internalEdges E S).card + 2 * A.card * S.card ≤
      S.card ^ 3 + S.card ^ 2) ∧
    (S.card < A.card →
      3 * A.card * (internalEdges E S).card + 2 * A.card * S.card <
        S.card ^ 3 + S.card ^ 2) := by
  classical
  have hs : 0 < S.card := card_pos.mpr hne
  have hsa : S.card ≤ A.card := card_le_card hS
  have hcard : (A \ S).card = A.card - S.card := card_sdiff_of_subset hS
  have hlocal (y : α) (hy : y ∈ A \ S) :
      2 * S.card + 3 * (internalEdges E S).card <
        S.card * (newEdges E S y).card := by
    obtain ⟨hyA, hyS⟩ := mem_sdiff.mp hy
    have hins : insert y S ⊆ A := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hyA
      · exact hS hz
    have hopt := opt (insert y S) hins (insert_nonempty y S)
    rw [card_insert_of_notMem hyS, card_internalEdges_insert E S y] at hopt
    exact insertion_degree_bound S.card (internalEdges E S).card
      (newEdges E S y).card hs (by simpa only [Nat.add_assoc] using hopt)
  have haggregate :
      (A.card - S.card) * (2 * S.card + 3 * (internalEdges E S).card) ≤
        S.card * (∑ y ∈ A \ S, (newEdges E S y).card) := by
    calc
      _ = ∑ _y ∈ A \ S, (2 * S.card + 3 * (internalEdges E S).card) := by
        simp [hcard]
      _ ≤ ∑ y ∈ A \ S, S.card * (newEdges E S y).card :=
        sum_le_sum (fun y hy => (hlocal y hy).le)
      _ = _ := by rw [mul_sum]
  have hstrict : S.card < A.card →
      (A.card - S.card) * (2 * S.card + 3 * (internalEdges E S).card) <
        S.card * (∑ y ∈ A \ S, (newEdges E S y).card) := by
    intro hproper
    have houtside : (A \ S).Nonempty := sdiff_nonempty_of_card_lt_card hproper
    calc
      _ = ∑ _y ∈ A \ S, (2 * S.card + 3 * (internalEdges E S).card) := by
        simp [hcard]
      _ < ∑ y ∈ A \ S, S.card * (newEdges E S y).card :=
        sum_lt_sum_of_nonempty houtside hlocal
      _ = _ := by rw [mul_sum]
  exact adjunction_bound_and_strict A.card S.card (internalEdges E S).card
    (∑ y ∈ A \ S, (newEdges E S y).card) hs hsa hbudget haggregate hstrict

end Erdos142Adjunction


namespace Erdos142Adjunction

open Finset

theorem internalEdges_apEdges_card (N : ℕ) {A U : Finset ℕ} (hU : U ⊆ A) :
    (internalEdges (apEdges N A) U).card = (progressions N U).card := by
  rw [internalEdges, apEdges_filter N hU, apEdges_card]

/-- The finite adjunction inequality from desk note 264089, including strictness
when the minimizing subset is smaller than its ambient four-term-free set. -/
theorem minimizer_adjunction (N : ℕ) (A S : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (hS : S ⊆ A) (hne : S.Nonempty)
    (opt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (progressions N S).card) * T.card ^ 3 ≤
        (T.card + (progressions N T).card) * S.card ^ 3) :
    (3 * A.card * (progressions N S).card + 2 * A.card * S.card ≤
      S.card ^ 3 + S.card ^ 2) ∧
    (S.card < A.card →
      3 * A.card * (progressions N S).card + 2 * A.card * S.card <
        S.card ^ 3 + S.card ^ 2) := by
  have hbudget := incidence_budget (apEdges N A) A S hS
    (fun e he => apEdges_spec he)
    (fun p hp => apEdges_pair_cap N hfree hS hp)
  have hopt : ∀ T ⊆ A, T.Nonempty →
      (S.card + (internalEdges (apEdges N A) S).card) * T.card ^ 3 ≤
        (T.card + (internalEdges (apEdges N A) T).card) * S.card ^ 3 := by
    intro T hT hnT
    rw [internalEdges_apEdges_card N hS, internalEdges_apEdges_card N hT]
    exact opt T hT hnT
  have h := generic_minimizer_adjunction (apEdges N A) A S hS hne hbudget hopt
  simpa only [internalEdges_apEdges_card N hS] using h

/-- The same theorem in the literal progression interface used by PR 51046.
No interval-flatness, sumset, asymptotic, or density hypothesis is needed. -/
theorem canonical_minimizer_adjunction (N : ℕ) (A : Finset ℕ)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    let P (U : Finset ℕ) :=
      (U ×ˢ Icc 1 N).filter (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)
    ∀ S ⊆ A, S.Nonempty →
      (∀ T ⊆ A, T.Nonempty →
        (S.card + (P S).card) * T.card ^ 3 ≤
          (T.card + (P T).card) * S.card ^ 3) →
      (3 * A.card * (P S).card + 2 * A.card * S.card ≤ S.card ^ 3 + S.card ^ 2) ∧
      (S.card < A.card →
        3 * A.card * (P S).card + 2 * A.card * S.card < S.card ^ 3 + S.card ^ 2) := by
  dsimp only
  intro S hS hne opt
  exact minimizer_adjunction N A S hfree hS hne opt

end Erdos142Adjunction
#print axioms Erdos142Adjunction.no_two_extrapolations
#print axioms Erdos142Adjunction.pair_completion_card_le_two
#print axioms Erdos142Adjunction.insertion_degree_bound
#print axioms Erdos142Adjunction.incidence_budget
#print axioms Erdos142Adjunction.apEdges_card
#print axioms Erdos142Adjunction.apEdges_pair_cap
#print axioms Erdos142Adjunction.generic_minimizer_adjunction
#print axioms Erdos142Adjunction.minimizer_adjunction
#print axioms Erdos142Adjunction.canonical_minimizer_adjunction
