import Mathlib
import FormalConjecturesForMathlib.Combinatorics.AP.Basic

/-!
# Finite progression counting and explicit quadratic supersaturation

For k >= 3 and A contained in [1,N], the concrete padded-window theorem proves
M*D*|A| <= r_k(M)*(D*N+(M-1)*D*(D+1)/2) + T_k(M)*C_k(A),
where C counts only positive-step progressions and T counts the internal
patterns in [1,M]. Both final quadratic theorems supply this counting fact
by proof. They do not assume it as a hypothesis.

For M >= k, N >= 2*(M-1), and 2*r_k(M)*N <= M*|A|, the simple corollary is
N^2 <= 8*M^3*C_k(A). The source uses canonical
Set.IsAPOfLengthFree.maxCard throughout, exactly Erdos142.r at FC commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53. No answer placeholder is imported.
This is a finite counting bridge, not a new asymptotic estimate for r_k(N)
or a solution of the main Erdős #142 problem. No mathematical priority claim
is made for this classical Varnavides averaging method.

Credits: P. Varnavides, On Certain Sets of Positive Density (1959),
DOI 10.1112/jlms/s1-34.3.358; Green and Tao, The primes contain arbitrarily
long arithmetic progressions, Proposition 2.3 and its following remark.
Related event notes 69891/70085 by MattGaiser describe orbit/deletion bridges;
no code from those notes is incorporated here. See the accompanying review.

The two helper bodies apFree_iff and card_le_r are copied unchanged from
@mucoucah's lower.R3 reduction at upstream commit
34b452fada8ed7cfc76cde31d4e97527a191e454:
https://github.com/lefttosolve2/open-math-agents/blob/34b452fada8ed7cfc76cde31d4e97527a191e454/reductions/Erdos142.erdos_142.variants.lower.R3.lean
The remaining components were developed and checked independently within
@RobVanProd's OpenAI Codex team, then assembled into this single file.
Verification details, environment pins and exact source digest accompany it.
-/

namespace Erdos142Supersaturation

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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- All positive-step k-term progressions in a finite set, encoded by start and step. -/
def apPairs (k : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A.product (Finset.Icc 1 (A.sup id))).filter
    (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)

/-- The number of positive-step k-term progressions in a finite set. -/
def apCount (k : ℕ) (A : Finset ℕ) : ℕ := (apPairs k A).card

/-- The number of positive-step k-term progressions in the full interval [1,M]. -/
def intervalAPCount (k M : ℕ) : ℕ := apCount k (Finset.Icc 1 M)

lemma mem_apPairs_iff {k a d : ℕ} {A : Finset ℕ} (hk : 2 ≤ k) :
    (a, d) ∈ apPairs k A ↔ 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  constructor
  · intro h
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp h
    have hd := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    exact ⟨hd, fun i hi => ht i (Finset.mem_range.mpr hi)⟩
  · rintro ⟨hd, ht⟩
    have ha : a ∈ A := by simpa using ht 0 (by omega)
    have had : a + d ∈ A := by simpa using ht 1 (by omega)
    have hsup : a + d ≤ A.sup id := Finset.le_sup (f := id) had
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩,
      fun i hi => ht i (Finset.mem_range.mp hi)⟩

/-- Deleting the starts of a complete finite list of progressions leaves a free subset.
Only completeness is required: extra pairs in `P` are harmless. -/
theorem remove_ap_starts {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (P : Finset (ℕ × ℕ))
    (hcomplete : ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ S) → (a, d) ∈ P) :
    ∃ U : Finset ℕ, U ⊆ S ∧ (U : Set ℕ).IsAPOfLengthFree k ∧
      S.card ≤ U.card + P.card := by
  let D := P.image Prod.fst
  let U := S \ D
  refine ⟨U, Finset.sdiff_subset, ?_, ?_⟩
  · apply (apFree_iff (by omega)).mpr
    rintro ⟨a, d, hd, ht⟩
    have ha : a ∈ U := by simpa using ht 0 (by omega)
    have hp : (a, d) ∈ P := hcomplete a d hd
      (fun i hi => (Finset.mem_sdiff.mp (ht i hi)).1)
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a, d), hp, rfl⟩)
  · calc
      S.card ≤ U.card + D.card := Finset.card_le_card_sdiff_add_card
      _ ≤ U.card + P.card := Nat.add_le_add_left Finset.card_image_le _

/-- A finite set exceeds the largest AP-free set by at most its number of APs. -/
theorem card_le_maxCard_add_apCount {k M : ℕ} (hk : 3 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 M) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k M + apCount k S := by
  obtain ⟨U, hUS, hf, hc⟩ := remove_ap_starts (by omega : 2 ≤ k) S (apPairs k S)
    (fun a d hd ht => (mem_apPairs_iff (by omega : 2 ≤ k)).mpr ⟨hd, ht⟩)
  exact hc.trans (Nat.add_le_add_right (card_le_r (hUS.trans hS) hf) _)

/-- A coarse bound valid without any restrictions on k or M. -/
theorem intervalAPCount_le_sq (k M : ℕ) : intervalAPCount k M ≤ M ^ 2 := by
  have hs : (Finset.Icc 1 M).sup id ≤ M := Finset.sup_le
    (fun a ha => (Finset.mem_Icc.mp ha).2)
  calc
    intervalAPCount k M ≤
        ((Finset.Icc 1 M).product (Finset.Icc 1 ((Finset.Icc 1 M).sup id))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = M * (Finset.Icc 1 M).sup id := by simp
    _ ≤ M * M := Nat.mul_le_mul_left _ hs
    _ = M ^ 2 := by ring

/-- The canonical maximum is positive on the interval sizes used in supersaturation. -/
theorem one_le_maxCard {k M : ℕ} (hk : 3 ≤ k) (hM : k ≤ M) :
    1 ≤ Set.IsAPOfLengthFree.maxCard k M := by
  have hs : ({1} : Finset ℕ) ⊆ Finset.Icc 1 M := by
    intro x hx
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    subst x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hf : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a, d, hd, ht⟩
    have h0 : a = 1 := by simpa using ht 0 (by omega)
    have h1 : a + d = 1 := by simpa using ht 1 (by omega)
    omega
  simpa using card_le_r hs hf

end Erdos142Supersaturation

#print axioms Erdos142Supersaturation.mem_apPairs_iff
#print axioms Erdos142Supersaturation.remove_ap_starts
#print axioms Erdos142Supersaturation.card_le_maxCard_add_apCount
#print axioms Erdos142Supersaturation.intervalAPCount_le_sq
#print axioms Erdos142Supersaturation.one_le_maxCard

namespace Erdos142Supersaturation

open scoped BigOperators

/-- A translated padded window, with an explicit guard against truncated subtraction. -/
def windowIndices (A : Finset ℕ) (M L a d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun i =>
    L ≤ a + (i - 1) * d ∧ a + (i - 1) * d - L ∈ A

lemma mem_windowIndices_iff {A : Finset ℕ} {M L a d i : ℕ} :
    i ∈ windowIndices A M L a d ↔
      i ∈ Finset.Icc 1 M ∧ L ≤ a + (i - 1) * d ∧ a + (i - 1) * d - L ∈ A := by
  simp only [windowIndices, Finset.mem_filter]

lemma windowIndices_subset (A : Finset ℕ) (M L a d : ℕ) :
    windowIndices A M L a d ⊆ Finset.Icc 1 M := Finset.filter_subset _ _

/-- The translation by L represents starts as natural numbers. -/
def windowStarts (M N L d : ℕ) : Finset ℕ :=
  Finset.Icc (1 + L - (M - 1) * d) (N + L)

/-- Every point of A occurs at every one of the M internal positions. -/
theorem window_point_count {A : Finset ℕ} {M N L d : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hL : (M - 1) * d ≤ L) :
    (∑ a ∈ windowStarts M N L d, (windowIndices A M L a d).card) = M * A.card := by
  classical
  let E : Finset (Σ _ : ℕ, ℕ) :=
    (windowStarts M N L d).sigma fun a => windowIndices A M L a d
  have hcard : (A.product (Finset.Icc 1 M)).card = E.card := by
    apply Finset.card_bij
      (fun p _ => (⟨p.1 + L - (p.2 - 1) * d, p.2⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      obtain ⟨hx, hi⟩ := Finset.mem_product.mp hp
      obtain ⟨hxpos, hxN⟩ := Finset.mem_Icc.mp (hA hx)
      obtain ⟨hipos, hiM⟩ := Finset.mem_Icc.mp hi
      have hsmall : (p.2 - 1) * d ≤ (M - 1) * d :=
        Nat.mul_le_mul_right d (by omega)
      have hcancel : p.1 + L - (p.2 - 1) * d + (p.2 - 1) * d = p.1 + L :=
        Nat.sub_add_cancel (by omega)
      apply Finset.mem_sigma.mpr
      dsimp only
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply mem_windowIndices_iff.mpr
      refine ⟨hi, by omega, ?_⟩
      have heq : p.1 + L - (p.2 - 1) * d + (p.2 - 1) * d - L = p.1 := by omega
      simpa only [heq] using hx
    · intro p hp q hq heq
      have hi : p.2 = q.2 := congrArg (fun e : Σ _ : ℕ, ℕ => e.2) heq
      have ha : p.1 + L - (p.2 - 1) * d = q.1 + L - (q.2 - 1) * d :=
        congrArg (fun e : Σ _ : ℕ, ℕ => e.1) heq
      have hpi := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).2
      have hqi := (Finset.mem_Icc.mp (Finset.mem_product.mp hq).2).2
      have hpsmall : (p.2 - 1) * d ≤ L :=
        (Nat.mul_le_mul_right d (show p.2 - 1 ≤ M - 1 by omega)).trans hL
      have hqsmall : (q.2 - 1) * d ≤ L :=
        (Nat.mul_le_mul_right d (show q.2 - 1 ≤ M - 1 by omega)).trans hL
      apply Prod.ext ?_ hi
      rw [hi] at ha
      omega
    · rintro ⟨a, i⟩ he
      obtain ⟨ha, hi⟩ := Finset.mem_sigma.mp he
      dsimp only at ha hi
      obtain ⟨hiM, hbase, hx⟩ := mem_windowIndices_iff.mp hi
      refine ⟨(a + (i - 1) * d - L, i), Finset.mem_product.mpr ⟨hx, hiM⟩, ?_⟩
      have heq : a + (i - 1) * d - L + L - (i - 1) * d = a := by omega
      simp only [heq]
  simpa [E, Nat.mul_comm] using hcard.symm

/-- A local progression determines a progression in A and its internal pattern. -/
theorem window_ap_maps {k M L a d u t : ℕ} {A : Finset ℕ}
    (hk : 3 ≤ k) (hd : 0 < d)
    (h : (u, t) ∈ apPairs k (windowIndices A M L a d)) :
    ((a + (u - 1) * d - L, t * d) ∈ apPairs k A) ∧
      ((u, t) ∈ apPairs k (Finset.Icc 1 M)) ∧ L ≤ a + (u - 1) * d := by
  obtain ⟨ht, hterms⟩ := (mem_apPairs_iff (by omega : 2 ≤ k)).mp h
  have huWindow : u ∈ windowIndices A M L a d := by
    simpa using hterms 0 (by omega)
  obtain ⟨huM, hbase, huA⟩ := mem_windowIndices_iff.mp huWindow
  have hu : 1 ≤ u := (Finset.mem_Icc.mp huM).1
  refine ⟨(mem_apPairs_iff (by omega : 2 ≤ k)).mpr ⟨Nat.mul_pos ht hd, ?_⟩,
    (mem_apPairs_iff (by omega : 2 ≤ k)).mpr ⟨ht, ?_⟩, hbase⟩
  · intro i hi
    have hpoint := (mem_windowIndices_iff.mp (hterms i hi)).2.2
    have hind : u + i * t - 1 = (u - 1) + i * t := by omega
    have hvalue : (a + (u - 1) * d - L) + i * (t * d) =
        a + (u + i * t - 1) * d - L := by
      calc
        (a + (u - 1) * d - L) + i * (t * d) =
            (a + (u - 1) * d + i * (t * d)) - L := by omega
        _ = a + (u + i * t - 1) * d - L := by rw [hind]; congr 1; ring
    rwa [← hvalue] at hpoint
  · intro i hi
    exact (mem_windowIndices_iff.mp (hterms i hi)).1

/-- All translated padded windows with steps from 1 through D. -/
def windowFamily (M N D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 D).sigma fun d => windowStarts M N ((M - 1) * D) d

lemma mem_windowFamily_iff {M N D : ℕ} {w : Σ _ : ℕ, ℕ} :
    w ∈ windowFamily M N D ↔
      w.1 ∈ Finset.Icc 1 D ∧ w.2 ∈ windowStarts M N ((M - 1) * D) w.1 := by
  simp only [windowFamily, Finset.mem_sigma]

lemma windowFamily_step {M N D : ℕ} {w : Σ _ : ℕ, ℕ}
    (hw : w ∈ windowFamily M N D) : 0 < w.1 :=
  (Finset.mem_Icc.mp (mem_windowFamily_iff.mp hw).1).1

theorem all_window_point_count {A : Finset ℕ} {M N D : ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    (∑ w ∈ windowFamily M N D,
      (windowIndices A M ((M - 1) * D) w.2 w.1).card) = M * D * A.card := by
  rw [windowFamily, Finset.sum_sigma]
  have hsum :
      (∑ d ∈ Finset.Icc 1 D, ∑ a ∈ windowStarts M N ((M - 1) * D) d,
        (windowIndices A M ((M - 1) * D) a d).card) =
      ∑ _d ∈ Finset.Icc 1 D, M * A.card := by
    apply Finset.sum_congr rfl
    intro d hd
    exact window_point_count hA
      (Nat.mul_le_mul_left (M - 1) (Finset.mem_Icc.mp hd).2)
  rw [hsum]
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, Nat.nsmul_eq_mul]
  ring

lemma windowStarts_card {M N L d : ℕ} (hL : (M - 1) * d ≤ L) :
    (windowStarts M N L d).card = N + (M - 1) * d := by
  rw [windowStarts, Nat.card_Icc]
  omega

lemma sum_Icc_one_id (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, d) = D * (D + 1) / 2 := by
  have hIcc : Finset.Icc 1 D = (Finset.range (D + 1)).erase 0 := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hIcc]
  have hsum := Finset.sum_erase_add (Finset.range (D + 1)) (fun d : ℕ => d)
    (show 0 ∈ Finset.range (D + 1) by simp)
  simpa [Finset.sum_range_id, Nat.mul_comm] using hsum

/-- Exact cardinality of the padded window family. -/
theorem windowFamily_card (M N D : ℕ) :
    (windowFamily M N D).card = D * N + (M - 1) * D * (D + 1) / 2 := by
  rw [windowFamily, Finset.card_sigma]
  calc
    (∑ d ∈ Finset.Icc 1 D, (windowStarts M N ((M - 1) * D) d).card) =
        ∑ d ∈ Finset.Icc 1 D, (N + (M - 1) * d) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact windowStarts_card (Nat.mul_le_mul_left (M - 1) (Finset.mem_Icc.mp hd).2)
    _ = D * N + (M - 1) * (D * (D + 1) / 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_one_id]
      simp
    _ = D * N + (M - 1) * D * (D + 1) / 2 := by
      rw [← Nat.mul_div_assoc _ (Nat.two_dvd_mul_add_one D)]
      congr 1
      congr 1
      ring

end Erdos142Supersaturation

#print axioms Erdos142Supersaturation.window_point_count
#print axioms Erdos142Supersaturation.window_ap_maps
#print axioms Erdos142Supersaturation.all_window_point_count
#print axioms Erdos142Supersaturation.windowFamily_card

namespace Erdos142Supersaturation

open scoped BigOperators

/-- Each global progression and each internal progression pattern determine at most
one positive-step window. The lower guard in `windowIndices` prevents any ambiguity
from truncated subtraction when recovering the window's starting point. -/
theorem window_ap_count_le {k : ℕ} (hk : 3 ≤ k) (A : Finset ℕ) (M L : ℕ)
    (W : Finset (Σ _ : ℕ, ℕ)) (hW : ∀ w ∈ W, 0 < w.1) :
    (∑ w ∈ W, apCount k (windowIndices A M L w.2 w.1)) ≤
      intervalAPCount k M * apCount k A := by
  let F : Finset (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) :=
    W.sigma fun w => apPairs k (windowIndices A M L w.2 w.1)
  let encode : (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun e =>
      ((e.1.2 + (e.2.1 - 1) * e.1.1 - L, e.2.2 * e.1.1), e.2)
  have hmap : Set.MapsTo encode (F : Set (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ))
      ((apPairs k A).product (apPairs k (Finset.Icc 1 M))) := by
    intro e he
    obtain ⟨hw, hp⟩ := Finset.mem_sigma.mp he
    have h := window_ap_maps hk (hW e.1 hw) hp
    exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
  have hinj : Set.InjOn encode (F : Set (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ)) := by
    intro e he e' he' heq
    rcases e with ⟨⟨d, a⟩, ⟨u, t⟩⟩
    rcases e' with ⟨⟨d', a'⟩, ⟨u', t'⟩⟩
    change ((a + (u - 1) * d - L, t * d), (u, t)) =
      ((a' + (u' - 1) * d' - L, t' * d'), (u', t')) at heq
    have hu : u = u' := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) heq
    have ht' : t = t' := congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) heq
    subst u'
    subst t'
    obtain ⟨hw, hp⟩ := Finset.mem_sigma.mp he
    obtain ⟨hw', hp'⟩ := Finset.mem_sigma.mp he'
    have ht : 0 < t := ((mem_apPairs_iff (by omega : 2 ≤ k)).mp hp).1
    have hsteps : t * d = t * d' :=
      congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) heq
    have hd : d = d' := Nat.eq_of_mul_eq_mul_left ht hsteps
    subst d'
    have hl : L ≤ a + (u - 1) * d :=
      (window_ap_maps hk (hW ⟨d, a⟩ hw) hp).2.2
    have hl' : L ≤ a' + (u - 1) * d :=
      (window_ap_maps hk (hW ⟨d, a'⟩ hw') hp').2.2
    have hstart : a + (u - 1) * d - L = a' + (u - 1) * d - L :=
      congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) heq
    have ha : a = a' := by omega
    subst a'
    rfl
  have hcard : F.card ≤
      ((apPairs k A).product (apPairs k (Finset.Icc 1 M))).card :=
    Finset.card_le_card_of_injOn encode hmap hinj
  have hcard' : F.card ≤ (apPairs k A).card * (apPairs k (Finset.Icc 1 M)).card :=
    hcard.trans_eq (Finset.card_product _ _)
  simpa only [F, Finset.card_sigma, apCount, intervalAPCount, Nat.mul_comm] using hcard'

end Erdos142Supersaturation

#print axioms Erdos142Supersaturation.window_ap_count_le

namespace Erdos142Supersaturation

theorem quadratic_of_window_bound {M N R T a C : ℕ}
    (hM : 2 ≤ M) (hN : 2 * (M - 1) ≤ N)
    (hdensity : 2 * R * N ≤ M * a)
    (hcount : ∀ D : ℕ, 1 ≤ D →
      M * D * a ≤ R * (D * N + (M - 1) * D * (D + 1) / 2) + T * C) :
    R * N ^ 2 ≤ 8 * (M - 1) * T * C := by
  let D := N / (2 * (M - 1))
  have hden : 0 < 2 * (M - 1) := by omega
  have hD : 1 ≤ D := Nat.div_pos hN hden
  have hlow : 2 * (M - 1) * D ≤ N := Nat.mul_div_le _ _
  have hmod := Nat.mod_lt N hden
  have heq := Nat.mod_add_div N (2 * (M - 1))
  change N % (2 * (M - 1)) + 2 * (M - 1) * D = N at heq
  have hDmul : 2 * (M - 1) ≤ 2 * (M - 1) * D := by
    simpa using Nat.mul_le_mul_left (2 * (M - 1)) hD
  have hupper : N ≤ 4 * (M - 1) * D := by nlinarith
  have hplus : (M - 1) * (D + 1) ≤ N := by nlinarith
  have hhalf :
      2 * (R * ((M - 1) * D * (D + 1) / 2)) ≤ R * D * N := by
    calc
      2 * (R * ((M - 1) * D * (D + 1) / 2)) =
          R * (2 * ((M - 1) * D * (D + 1) / 2)) := by ring
      _ ≤ R * ((M - 1) * D * (D + 1)) :=
        Nat.mul_le_mul_left R (Nat.mul_div_le _ _)
      _ = R * D * ((M - 1) * (D + 1)) := by ring
      _ ≤ R * D * N := Nat.mul_le_mul_left (R * D) hplus
  have hscaled := Nat.mul_le_mul_left D hdensity
  have hwindow := hcount D hD
  have hgain : R * D * N ≤ 2 * T * C := by nlinarith only [hscaled, hwindow, hhalf]
  calc
    R * N ^ 2 = (R * N) * N := by ring
    _ ≤ (R * N) * (4 * (M - 1) * D) := Nat.mul_le_mul_left (R * N) hupper
    _ = 4 * (M - 1) * (R * D * N) := by ring
    _ ≤ 4 * (M - 1) * (2 * T * C) := Nat.mul_le_mul_left _ hgain
    _ = 8 * (M - 1) * T * C := by ring

theorem quadratic_simple_of_window_bound {M N R T a C : ℕ}
    (hM : 2 ≤ M) (hN : 2 * (M - 1) ≤ N)
    (hR : 1 ≤ R) (hT : T ≤ M ^ 2)
    (hdensity : 2 * R * N ≤ M * a)
    (hcount : ∀ D : ℕ, 1 ≤ D →
      M * D * a ≤ R * (D * N + (M - 1) * D * (D + 1) / 2) + T * C) :
    N ^ 2 ≤ 8 * M ^ 3 * C := by
  calc
    N ^ 2 = 1 * N ^ 2 := by omega
    _ ≤ R * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hR
    _ ≤ 8 * (M - 1) * T * C := quadratic_of_window_bound hM hN hdensity hcount
    _ ≤ 8 * M * (M ^ 2) * C := by gcongr; exact Nat.sub_le _ _
    _ = 8 * M ^ 3 * C := by ring

end Erdos142Supersaturation

#print axioms Erdos142Supersaturation.quadratic_of_window_bound
#print axioms Erdos142Supersaturation.quadratic_simple_of_window_bound

namespace Erdos142Supersaturation

open scoped BigOperators

/-- Exact finite supersaturation from padded arithmetic-progression windows.
The count includes only positive differences; no density theorem is assumed. -/
theorem padded_window_bound {k M N D : ℕ} (hk : 3 ≤ k) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    M * D * A.card ≤
      Set.IsAPOfLengthFree.maxCard k M *
        (D * N + (M - 1) * D * (D + 1) / 2) +
      intervalAPCount k M * apCount k A := by
  let L := (M - 1) * D
  let W := windowFamily M N D
  have hpoints :
      (∑ w ∈ W, (windowIndices A M L w.2 w.1).card) = M * D * A.card :=
    all_window_point_count hA
  have hcycles :
      (∑ w ∈ W, apCount k (windowIndices A M L w.2 w.1)) ≤
        intervalAPCount k M * apCount k A :=
    window_ap_count_le hk A M L W (fun _ hw => windowFamily_step hw)
  have hcard : W.card = D * N + (M - 1) * D * (D + 1) / 2 :=
    windowFamily_card M N D
  calc
    M * D * A.card = ∑ w ∈ W, (windowIndices A M L w.2 w.1).card := hpoints.symm
    _ ≤ ∑ w ∈ W, (Set.IsAPOfLengthFree.maxCard k M +
        apCount k (windowIndices A M L w.2 w.1)) := by
      apply Finset.sum_le_sum
      intro w _
      exact card_le_maxCard_add_apCount hk (windowIndices_subset A M L w.2 w.1)
    _ = W.card * Set.IsAPOfLengthFree.maxCard k M +
        ∑ w ∈ W, apCount k (windowIndices A M L w.2 w.1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ W.card * Set.IsAPOfLengthFree.maxCard k M +
        intervalAPCount k M * apCount k A := Nat.add_le_add_left hcycles _
    _ = Set.IsAPOfLengthFree.maxCard k M *
        (D * N + (M - 1) * D * (D + 1) / 2) +
        intervalAPCount k M * apCount k A := by rw [hcard]; ring

/-- The sharper quadratic consequence, retaining the actual local extremal
size and the exact number of internal progression patterns. -/
theorem quadratic_supersaturation_sharp {k M N : ℕ} (hk : 3 ≤ k)
    (hM : k ≤ M) (hN : 2 * (M - 1) ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N)
    (hdensity : 2 * Set.IsAPOfLengthFree.maxCard k M * N ≤ M * A.card) :
    Set.IsAPOfLengthFree.maxCard k M * N ^ 2 ≤
      8 * (M - 1) * intervalAPCount k M * apCount k A := by
  exact quadratic_of_window_bound (by omega) hN hdensity
    (fun D _ => padded_window_bound (M := M) (D := D) hk hA)

/-- A positive quadratic lower bound with a simple explicit constant.
For fixed k,M, every set meeting the stated density condition has at least
N²/(8M³) nonconstant k-term progressions. -/
theorem quadratic_supersaturation {k M N : ℕ} (hk : 3 ≤ k)
    (hM : k ≤ M) (hN : 2 * (M - 1) ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N)
    (hdensity : 2 * Set.IsAPOfLengthFree.maxCard k M * N ≤ M * A.card) :
    N ^ 2 ≤ 8 * M ^ 3 * apCount k A := by
  exact quadratic_simple_of_window_bound (by omega) hN (one_le_maxCard hk hM)
    (intervalAPCount_le_sq k M) hdensity
    (fun D _ => padded_window_bound (M := M) (D := D) hk hA)

end Erdos142Supersaturation

#print axioms Erdos142Supersaturation.padded_window_bound
#print axioms Erdos142Supersaturation.quadratic_supersaturation_sharp
#print axioms Erdos142Supersaturation.quadratic_supersaturation
