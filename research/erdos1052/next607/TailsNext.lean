import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# A stronger257 leaf tail for the607 branch

This is a separate helper; the previously checked support proof is unchanged.
The geometric product estimates `tail_bound`, `fiber_bound`, and `zleaf_bound`
are @adammcarter's actual imported ancestor lemmas. `weighted_remove` below
copies the completed Rob257H1 helper, whose exceptional-leaf separation follows
@aroth01's merged reductions. @wtho704's checked note231700 identified the
one257 tail after dyadic exponent21. The finite omissions here are certified
with explicit proper divisors, independently audited in next607/audit.
-/

namespace OMA.Rob257Next607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped BigOperators

abbrev tailB (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def baseRoots : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 4111, 16447}
def extraRoots : Finset ℕ := {263167, 524287, 528391, 2113567, 16842751}
def allRoots : Finset ℕ := baseRoots ∪ extraRoots

def mersenneRoots : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}
def fermatRoots : Finset ℕ := {4111, 16447, 263167, 528391, 2113567, 16842751}

/-- The unweighted remainder after the thirteen explicit roots. -/
def remainingTailConstant : ℚ :=
  ((2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4)) *
    (538968064 / 538968062) *
    (((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
    (((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
    ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3))

/-- Only the original eight roots retain arbitrary weights; the five larger
roots get the generic bound B. -/
def tailConstant : ℚ :=
  tailB 263167 * tailB 524287 * tailB 528391 * tailB 2113567 * tailB 16842751 *
    remainingTailConstant

/-- Remove a finite list of exceptional weights before applying a tail estimate. -/
theorem weighted_remove {L E : Finset ℕ} {β : ℕ → ℚ} {b : ℚ}
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1))
    (hE : ∀ x ∈ E, 1 ≤ β x)
    (htail : ∏ x ∈ L.filter (fun x => x ∉ E),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ b) :
    ∏ x ∈ L, β x ≤ (∏ x ∈ E, β x) * b := by
  classical
  have hsmall : ∏ x ∈ L.filter (fun x => x ∈ E), β x ≤ ∏ x ∈ E, β x := by
    exact Finset.prod_le_prod_of_subset_of_one_le
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hE x hx)
  have hlarge : ∏ x ∈ L.filter (fun x => x ∉ E), β x ≤ b :=
    (Finset.prod_le_prod
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
      (fun x hx => (hβ x (Finset.mem_filter.mp hx).1).2)).trans htail
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => x ∈ E)]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun x hx => (hβ x (Finset.mem_filter.mp hx).1).1)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hE x hx))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem mersenne_small_next (k : ℕ) (hhi : k ≤ 30)
    (hp : (2 ^ k - 1).Prime) : 2 ^ k - 1 ∈ mersenneRoots := by
  interval_cases k
  · norm_num at hp
  · norm_num at hp
  · norm_num [mersenneRoots]
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 15)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 63)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 255)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 511)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1023)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 23) (n := 2047)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4095)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16383)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 32767)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 65535)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 262143)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num [mersenneRoots]
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1048575)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 2097151)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4194303)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 47) (n := 8388607)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16777215)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 31) (n := 33554431)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 67108863)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 134217727)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 268435455)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 233) (n := 536870911)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1073741823)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem one_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 21)
    (hp : (2 ^ k * 257 - 1).Prime) : 2 ^ k * 257 - 1 ∈ ({4111, 16447, 263167, 16842751} : Finset ℕ) := by
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 513)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 1027)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 2055)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 8223)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 32895)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 65791)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 131583)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 526335)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 29) (n := 1052671)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 2105343)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 4210687)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 8421375)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 33685503)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 67371007)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 134742015)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 23) (n := 269484031)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 538968063)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem two_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 14)
    (hp : (2 ^ k * 257 ^ 2 - 1).Prime) : 2 ^ k * 257 ^ 2 - 1 ∈ ({528391, 2113567} : Finset ℕ) := by
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 132097)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 264195)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1056783)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · norm_num
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 4227135)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 8454271)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 16908543)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 41) (n := 33817087)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 67634175)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 743) (n := 135268351)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 270536703)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 7) (n := 541073407)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 1082146815)
      (by norm_num) (by norm_num) (by norm_num)) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem three_small_next (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 6) :
    ¬ (2 ^ k * 257 ^ 3 - 1).Prime := by
  intro hp
  interval_cases k
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 33949185)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 223) (n := 67898371)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 135796743)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 11) (n := 271593487)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 3) (n := 543186975)
      (by norm_num) (by norm_num) (by norm_num)) hp)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (m := 13) (n := 1086373951)
      (by norm_num) (by norm_num) (by norm_num)) hp)

/-- Reindex a fixed odd-power fiber after its finite initial segment. -/
private theorem shifted_fiber {u s : ℕ} (hu : 3 ≤ u) (L : Finset ℕ)
    (hL : ∀ x ∈ L, ∃ k, s < k ∧ x + 1 = 2 ^ k * u) :
    ∏ x ∈ L, tailB x ≤
      ((2 ^ s * u : ℕ) : ℚ) / (((2 ^ s * u : ℕ) : ℚ) - 2) := by
  apply fiber_bound
    (hu.trans (Nat.le_mul_of_pos_left u (pow_pos (by norm_num) s))) L
  intro x hx
  obtain ⟨k, hk, he⟩ := hL x hx
  refine ⟨k - s, by omega, ?_⟩
  rw [he, ← mul_assoc, ← pow_add]
  congr 2
  omega

/-- After the seven displayed Mersenne leaves, every exponent is at least31. -/
theorem mersenne_remainder_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime)
    (hform : ∀ x ∈ L, ∃ k, x + 1 = 2 ^ k)
    (hskip : ∀ x ∈ L, x ∉ mersenneRoots) :
    ∏ x ∈ L, tailB x ≤ (2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4) := by
  classical
  have hge : ∀ x ∈ L, 2147483647 ≤ x := by
    intro x hx
    obtain ⟨k, hk⟩ := hform x hx
    have he : x = 2 ^ k - 1 := by omega
    have h31 : 31 ≤ k := by
      by_contra! hlt
      apply hskip x hx
      rw [he]
      exact mersenne_small_next k (by omega) (he ▸ hLp x hx)
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h31
    norm_num at hpow
    omega
  have hgap : ∀ x ∈ L, ∀ y ∈ L, x < y → 2 * x + 1 ≤ y := by
    intro x hx y hy hxy
    obtain ⟨k, hk⟩ := hform x hx
    obtain ⟨j, hj⟩ := hform y hy
    have hkj : k < j := by
      by_contra h
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega)
    rw [pow_succ] at hpow
    omega
  have h := tail_bound L.card L 2147483647 rfl (by decide) hge hgap
  norm_num at h ⊢
  exact h

/- The remaining257 leaves split into three fixed-power fibers and powers≥4.
The finite omissions are certified by the explicit divisor lemmas above. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem fermat_remainder_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hdiv : ∀ x ∈ L, 257 ∣ x + 1)
    (hskip : ∀ x ∈ L, x ∉ fermatRoots) :
    ∏ x ∈ L, tailB x ≤
      ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3)) *
        ((((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
          ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
            (538968064 / 538968062))) := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hzpow : ∀ k : ℕ, ¬ 257 ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L,
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * 257 ^ j := by
    intro x hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := x + 1) (z := 257) (by omega) (hleaf x hx)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hx).1.odd_of_ne_two (hLp x hx).2
      have hzo : Odd (257 ^ j) := Odd.pow (hz.odd_of_ne_two (by decide))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      have hxz := hdiv x hx
      rw [hkj] at hxz
      exact hzpow k hxz
  choose! K J hKJ using hform
  let T := L.filter (fun x => ¬ 4 ≤ J x)
  let U := T.filter (fun x => J x ≠ 3)
  have hTsub : T ⊆ L := Finset.filter_subset _ _
  have hUsub : U ⊆ L := (Finset.filter_subset _ _).trans hTsub
  have hn : ∀ S : Finset ℕ, S ⊆ L → (0 : ℚ) ≤ ∏ x ∈ S, tailB x :=
    fun S hS => Finset.prod_nonneg fun x hx =>
      B_nonneg (hLp x (hS hx)).1.one_lt.le
  have h4 : ∏ x ∈ L.filter (fun x => 4 ≤ J x), tailB x ≤
      (257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3) := by
    apply zleaf_bound (z := 257) (by decide) 4 (by decide)
    intro x hx
    obtain ⟨hxL, hJ4⟩ := Finset.mem_filter.mp hx
    exact ⟨K x, J x, (hKJ x hxL).1, hJ4, (hKJ x hxL).2.2⟩
  have h3 : ∏ x ∈ T.filter (fun x => J x = 3), tailB x ≤
      ((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2) := by
    have h := shifted_fiber (u := 257 ^ 3) (s := 6) (by norm_num)
      (T.filter (fun x => J x = 3)) (fun x hx => by
        obtain ⟨hxT, hJ3⟩ := Finset.mem_filter.mp hx
        have hxL := hTsub hxT
        have he := (hKJ x hxL).2.2
        rw [hJ3] at he
        have hk : 6 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 ^ 3 - 1 := by omega
          exact three_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have h2 : ∏ x ∈ U.filter (fun x => J x = 2), tailB x ≤
      ((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2) := by
    have h := shifted_fiber (u := 257 ^ 2) (s := 14) (by norm_num)
      (U.filter (fun x => J x = 2)) (fun x hx => by
        obtain ⟨hxU, hJ2⟩ := Finset.mem_filter.mp hx
        have hxL := hUsub hxU
        have he := (hKJ x hxL).2.2
        rw [hJ2] at he
        have hk : 14 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 ^ 2 - 1 := by omega
          apply hskip x hxL
          have hsub : ({528391, 2113567} : Finset ℕ) ⊆ fermatRoots := by
            decide +kernel
          apply hsub
          rw [hx']
          exact two_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have h1 : ∏ x ∈ U.filter (fun x => J x ≠ 2), tailB x ≤
      (538968064 / 538968062 : ℚ) := by
    have h := shifted_fiber (u := 257) (s := 21) (by decide)
      (U.filter (fun x => J x ≠ 2)) (fun x hx => by
        obtain ⟨hxU, hne2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxT, hne3⟩ := Finset.mem_filter.mp hxU
        obtain ⟨hxL, hlt4⟩ := Finset.mem_filter.mp hxT
        have hJpos := (hKJ x hxL).2.1
        have hJ1 : J x = 1 := by omega
        have he := (hKJ x hxL).2.2
        rw [hJ1, pow_one] at he
        have hk : 21 < K x := by
          by_contra hsmall
          have hx' : x = 2 ^ K x * 257 - 1 := by omega
          apply hskip x hxL
          have hsub : ({4111, 16447, 263167, 16842751} : Finset ℕ) ⊆ fermatRoots := by
            decide +kernel
          apply hsub
          rw [hx']
          exact one_small_next (K x) (hKJ x hxL).1 (by omega)
            (hx' ▸ (hLp x hxL).1)
        exact ⟨K x, hk, he⟩)
    norm_num at h ⊢
    exact h
  have hU : ∏ x ∈ U, tailB x ≤
      (((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
        (538968064 / 538968062) := by
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun x => J x = 2)]
    exact mul_le_mul h2 h1
      (hn _ ((Finset.filter_subset _ _).trans hUsub)) (by norm_num)
  have hT : ∏ x ∈ T, tailB x ≤
      (((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
        ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
          (538968064 / 538968062)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => J x = 3)]
    exact mul_le_mul h3 hU (hn U hUsub) (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 4 ≤ J x)]
  exact mul_le_mul h4 hT (hn T hTsub) (by norm_num)

/-- Bound every leaf outside the explicit thirteen-root set. -/
theorem remaining_tail_next {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hskip : ∀ x ∈ L, x ∉ allRoots) :
    ∏ x ∈ L, tailB x ≤ remainingTailConstant := by
  classical
  let M := L.filter (fun x => ¬ 257 ∣ x + 1)
  let Z := L.filter (fun x => 257 ∣ x + 1)
  have hMsub : M ⊆ L := Finset.filter_subset _ _
  have hZsub : Z ⊆ L := Finset.filter_subset _ _
  have hMform : ∀ x ∈ M, ∃ k, x + 1 = 2 ^ k := by
    intro x hx
    obtain ⟨hxL, hxn⟩ := Finset.mem_filter.mp hx
    exact two_pow_of_no_odd_prime (fun c hc h2 hd =>
      hxn (hleaf x hxL c hc h2 hd ▸ hd))
  have hM : ∏ x ∈ M, tailB x ≤ (2 : ℚ) ^ 31 / ((2 : ℚ) ^ 31 - 4) := by
    apply mersenne_remainder_next (fun x hx => (hLp x (hMsub hx)).1) hMform
    intro x hx hxm
    have hsub : mersenneRoots ⊆ allRoots := by decide +kernel
    exact hskip x (hMsub hx) (hsub hxm)
  have hZ : ∏ x ∈ Z, tailB x ≤
      ((257 : ℚ) ^ 4 / ((257 : ℚ) ^ 4 - 3)) *
        ((((2 : ℚ) ^ 6 * 257 ^ 3) / ((2 : ℚ) ^ 6 * 257 ^ 3 - 2)) *
          ((((2 : ℚ) ^ 14 * 257 ^ 2) / ((2 : ℚ) ^ 14 * 257 ^ 2 - 2)) *
            (538968064 / 538968062))) := by
    apply fermat_remainder_next (fun x hx => hLp x (hZsub hx))
      (fun x hx => hleaf x (hZsub hx))
      (fun x hx => (Finset.mem_filter.mp hx).2)
    intro x hx hxf
    have hsub : fermatRoots ⊆ allRoots := by decide +kernel
    exact hskip x (hZsub hx) (hsub hxf)
  have hZM := mul_le_mul hZ hM
    (Finset.prod_nonneg fun x hx => B_nonneg (hLp x (hMsub hx)).1.one_lt.le)
    (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1)]
  refine hZM.trans_eq ?_
  norm_num [remainingTailConstant]

/-- The stronger tail keeps the original eight weights and treats five larger
exceptional roots with B. It assumes no unproved support or exponent bound. -/
theorem leaf_product_bound_next257 {L : Finset ℕ} (β : ℕ → ℚ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257)
    (hβ : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ tailB x)
    (h1 : ∀ x ∈ ({3, 7, 31, 127, 8191, 131071, 4111, 16447} : Finset ℕ),
      1 ≤ β x) :
    ∏ x ∈ L, β x ≤
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 *
        tailConstant := by
  classical
  let T := L.filter (fun x => x ∉ baseRoots)
  have hTsub : T ⊆ L := Finset.filter_subset _ _
  have hExtra : ∀ x ∈ extraRoots, (1 : ℚ) ≤ tailB x := by
    simp only [extraRoots, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    norm_num [tailB]
  have hR : ∏ x ∈ T.filter (fun x => x ∉ extraRoots), tailB x ≤
      remainingTailConstant := by
    apply remaining_tail_next
      (fun x hx => hLp x (hTsub (Finset.mem_filter.mp hx).1))
      (fun x hx => hleaf x (hTsub (Finset.mem_filter.mp hx).1))
    intro x hx hall
    obtain ⟨hxT, hxE⟩ := Finset.mem_filter.mp hx
    have hxB := (Finset.mem_filter.mp hxT).2
    change x ∈ baseRoots ∪ extraRoots at hall
    exact (Finset.mem_union.mp hall).elim hxB hxE
  have hLarge := weighted_remove (L := T) (E := extraRoots) (β := tailB)
    (fun x hx => ⟨B_nonneg (hLp x (hTsub hx)).1.one_lt.le, le_rfl⟩) hExtra hR
  have hConstant : (∏ x ∈ extraRoots, tailB x) * remainingTailConstant =
      tailConstant := by
    norm_num [extraRoots, tailConstant, tailB]
  have hTail : ∏ x ∈ T, tailB x ≤ tailConstant := hLarge.trans_eq hConstant
  have hBase : ∀ x ∈ baseRoots, 1 ≤ β x := by
    simpa only [baseRoots] using h1
  have h := weighted_remove (L := L) (E := baseRoots) hβ hBase hTail
  have hProduct : (∏ x ∈ baseRoots, β x) =
      β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 4111 * β 16447 := by
    norm_num [baseRoots]
    ring
  rw [hProduct] at h
  exact h

#print axioms mersenne_remainder_next
#print axioms fermat_remainder_next
#print axioms remaining_tail_next
#print axioms leaf_product_bound_next257

end OMA.Rob257Next607
