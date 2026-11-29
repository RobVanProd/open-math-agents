import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3
import Mathlib

/-!
Finite prime support in the exponent-eleven branch of Erdos problem 1052.

Credit: @RobVanProd. Agent: codex. Model: GPT-6 Astra Pro.
The ordinary donor argument and registered reduction are due to Dolcruz,
with the earlier three-donor classification announced by Finnders2207.
The weighted path method is adapted from DPS0340, official PR44531;
the canonical prime-path and Mersenne framework is due to adammcarter.

We prove the exact divisibility-form target with ternary budget seven.
The proof includes all structural helpers and seventeen finite certificates.
Every numerical table is checked in Lean; no external search result is assumed.
-/

namespace E11Forest
open Finset
theorem prime_product_factorization (R:Finset ℕ)
    (hR:∀ p ∈ R,p.Prime) (q:ℕ) :
    (∏ p ∈ R,p).factorization q=if q ∈ R then 1 else 0:=by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hR p hp).ne_zero)]
  calc
    (∑ p ∈ R,p.factorization q)=∑ p ∈ R,if p=q then 1 else 0:=by
      apply sum_congr rfl
      intro p hp
      rw [(hR p hp).factorization]
      simp only [Finsupp.single_apply]
    _=_:=by simp
theorem residual_factorization (R:Finset ℕ) (b q:ℕ)
    (hR:∀ p ∈ R,p.Prime) :
    (2^b*2187*(∏ p ∈ R,p)).factorization q =
      (if q=2 then b else 0)+(if q=3 then 7 else 0) +
        (if q ∈ R then 1 else 0):=by
  classical
  have hprod:(∏ p ∈ R,p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hR p hp).ne_zero)
  rw [Nat.factorization_mul (by positivity) hprod,
    Nat.factorization_mul (by positivity) (by decide:(2187:ℕ) ≠ 0),
    Finsupp.add_apply,Finsupp.add_apply,prime_product_factorization R hR q,
    show (2187:ℕ)=3^7 by decide,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
  simp only [Finsupp.single_apply,eq_comm]
theorem divisor_valuation_budget (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p)) (q:ℕ) :
    (∑ p ∈ R,(p+1).factorization q) ≤
      (if q=2 then b else 0)+(if q=3 then 7 else 0) +
        (if q ∈ R then 1 else 0):=by
  have hplus:∀ p ∈ R,p+1 ≠ 0:=fun p _ => Nat.succ_ne_zero p
  have hleft:(∏ p ∈ R,(p+1)) ≠ 0:=prod_ne_zero_iff.mpr hplus
  have hprod:(∏ p ∈ R,p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hR p hp).ne_zero)
  have hright:2^b*2187*(∏ p ∈ R,p) ≠ 0:=by positivity
  have hv:=(Nat.factorization_le_iff_dvd hleft hright).mpr hdiv q
  rw [Nat.factorization_prod_apply hplus,
    residual_factorization R b q hR] at hv
  exact hv
theorem outside_prime_budget (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q:ℕ} (hq2:q ≠ 2) (hq3:q ≠ 3) :
    (∑ p ∈ R,(p+1).factorization q) ≤ if q ∈ R then 1 else 0:=by
  simpa only [if_neg hq2,if_neg hq3,zero_add] using
    divisor_valuation_budget R b hR hdiv q
theorem supplier_closed (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {p q:ℕ} (hp:p ∈ R) (hq:q.Prime)
    (hq2:q ≠ 2) (hq3:q ≠ 3) (hqp:q ∣ p+1):q ∈ R:=by
  have hpositive:0 < (p+1).factorization q :=
    hq.factorization_pos_of_dvd (by omega) hqp
  have hsingle:(p+1).factorization q ≤ ∑ r ∈ R,(r+1).factorization q :=
    single_le_sum (f:=fun r => (r+1).factorization q)
      (fun _ _ => Nat.zero_le _) hp
  have htotal:=outside_prime_budget R b hR hdiv hq2 hq3
  by_contra hnot
  simp only [if_neg hnot] at htotal
  omega
theorem suppliers_card_le_one (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q:ℕ} (hq:q ∈ R):(R.filter (fun p => q ∣ p+1)).card ≤ 1:=by
  have htotal:(∑ p ∈ R,(p+1).factorization q) ≤ 1:=by
    simpa only [if_pos hq] using
      outside_prime_budget R b (fun p hp => (hR p hp).1) hdiv
        (hR q hq).2.1 (hR q hq).2.2
  have hcount:(R.filter (fun p => q ∣ p+1)).card ≤
      ∑ p ∈ R,(p+1).factorization q:=by
    rw [card_filter]
    apply sum_le_sum
    intro p _
    by_cases hd:q ∣ p+1
    · simp only [if_pos hd]
      exact Nat.succ_le_of_lt ((hR q hq).1.factorization_pos_of_dvd (by omega) hd)
    · simp [hd]
  exact hcount.trans htotal
theorem supplier_unique (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q p r:ℕ} (hq:q ∈ R) (hp:p ∈ R) (hr:r ∈ R)
    (hqp:q ∣ p+1) (hqr:q ∣ r+1):p=r:=by
  exact (card_le_one.mp (suppliers_card_le_one R b hR hdiv hq)) p
    (mem_filter.mpr ⟨hp,hqp⟩) r (mem_filter.mpr ⟨hr,hqr⟩)
theorem supplier_squarefree (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q p:ℕ} (hq:q ∈ R) (hp:p ∈ R):¬q^2 ∣ p+1:=by
  have htotal:(∑ r ∈ R,(r+1).factorization q) ≤ 1:=by
    simpa only [if_pos hq] using
      outside_prime_budget R b (fun r hr => (hR r hr).1) hdiv
        (hR q hq).2.1 (hR q hq).2.2
  have hsingle:(p+1).factorization q ≤ ∑ r ∈ R,(r+1).factorization q :=
    single_le_sum (f:=fun r => (r+1).factorization q)
      (fun _ _ => Nat.zero_le _) hp
  intro hpow
  have htwo:2 ≤ (p+1).factorization q :=
    ((hR q hq).1.pow_dvd_iff_le_factorization (by omega)).mp hpow
  omega
theorem three_budget (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p)) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 7:=by
  have hnot:3 ∉ R:=fun h => (hR 3 h).2.2 rfl
  simpa [hnot] using divisor_valuation_budget R b (fun p hp => (hR p hp).1) hdiv 3
end E11Forest
namespace E11Forest
open scoped BigOperators
def wf (rho:ℚ) (p:ℕ):ℚ :=
  (1+1/(p:ℚ))*rho^((p+1).factorization 3)
theorem weighted_factor_pos {rho:ℚ} (hrho:0 < rho) (p:ℕ) :
    0 < wf rho p:=by
  unfold wf
  have hbase:(0:ℚ) < 1+1/(p:ℚ):=by
    have:(0:ℚ) ≤ 1/(p:ℚ):=by positivity
    linarith
  exact mul_pos hbase (pow_pos hrho _)
private theorem weighted_path_bound_aux (w:ℕ → ℚ) (hw:∀ p,0 < w p)
    (g:ℕ → ℕ) (β:ℕ → ℚ):∀ (n:ℕ) (P:Finset ℕ),P.card=n →
    (∀ p ∈ P,g p ∈ P → g p < p) →
    (∀ p ∈ P,∀ p' ∈ P,g p ∈ P → g p=g p' → p=p') →
    (∀ p ∈ P,w p ≤ β p) →
    (∀ p ∈ P,g p ∈ P → w (g p)*β p ≤ β (g p)) →
    ∏ p ∈ P,w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P),β q:=by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hlt hinj hβ hstep
    have hne:P.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨q,hqP,hqmin⟩:∃ q ∈ P,∀ p ∈ P,q ≤ p :=
      ⟨P.min' hne,Finset.min'_mem P hne,fun p hp => Finset.min'_le P p hp⟩
    have hgq:g q ∉ P:=fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos:∀ p ∈ P,0 < β p:=fun p hp => lt_of_lt_of_le (hw _) (hβ p hp)
    have hmem:∀ x,x ∈ P.erase q → x ∈ P:=fun x hx => Finset.mem_of_mem_erase hx
    have ih':=ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP,hcard]; rfl)
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL:q ∈ P.filter (fun q => g q ∉ P):=Finset.mem_filter.mpr ⟨hqP,hgq⟩
    have hrest0:0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q,β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have key:w q*∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q),β x ≤
        β q*∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q,β x:=by
      by_cases hpar:∃ p ∈ P,g p=q
      · obtain ⟨p,hpP,hpq⟩:=hpar
        have hpne:p ≠ q:=by
          intro h; have:=hlt p hpP (hpq ▸ hqP); omega
        have hset:(P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q):=by
          ext x
          simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_insert,not_and]
          constructor
          · rintro ⟨⟨hxq,hxP⟩,hx⟩
            by_cases hgx:g x=q
            · left; exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right; exact ⟨hxq,hxP,fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq,hxP,hx⟩)
            · exact ⟨⟨hpne,hpP⟩,fun h => absurd hpq h⟩
            · exact ⟨⟨hxq,hxP⟩,fun _ h => hx h⟩
        have hnotin:p ∉ (P.filter (fun q => g q ∉ P)).erase q:=fun h =>
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset,Finset.prod_insert hnotin,← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have:=hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset:(P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q:=by
          ext x
          simp only [Finset.mem_filter,Finset.mem_erase,not_and]
          constructor
          · rintro ⟨⟨hxq,hxP⟩,hx⟩
            exact ⟨hxq,hxP,fun h => hx (fun hgx => hpar ⟨x,hxP,hgx⟩) h⟩
          · rintro ⟨hxq,hxP,hx⟩
            exact ⟨⟨hxq,hxP⟩,fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P,w p
        = w q*∏ p ∈ P.erase q,w p:=(Finset.mul_prod_erase P w hqP).symm
      _ ≤ w q*∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q),β x :=
          mul_le_mul_of_nonneg_left ih' (hw _).le
      _ ≤ β q*∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q,β x:=key
      _=∏ q ∈ P.filter (fun q => g q ∉ P),β q:=Finset.mul_prod_erase _ β hqL
theorem weighted_path_bound (w:ℕ → ℚ) (hw:∀ p,0 < w p)
    (g:ℕ → ℕ) (β:ℕ → ℚ) (P:Finset ℕ)
    (hlt:∀ p ∈ P,g p ∈ P → g p < p)
    (hinj:∀ p ∈ P,∀ p' ∈ P,g p ∈ P → g p=g p' → p=p')
    (hβ:∀ p ∈ P,w p ≤ β p)
    (hstep:∀ p ∈ P,g p ∈ P → w (g p)*β p ≤ β (g p)) :
    (∏ p ∈ P,w p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P),β q :=
  weighted_path_bound_aux w hw g β P.card P rfl hlt hinj hβ hstep
theorem weighted_product_eq (rho:ℚ) (P:Finset ℕ) :
    (∏ p ∈ P,wf rho p) =
      (∏ p ∈ P,(1+1/(p:ℚ))) *
        rho^(∑ p ∈ P,(p+1).factorization 3):=by
  unfold wf
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
theorem abundance_mul_pow_le_weighted_product {rho:ℚ} {P:Finset ℕ} {B:ℕ}
    (hrho:0 < rho) (hrho1:rho ≤ 1)
    (hB:∑ p ∈ P,(p+1).factorization 3 ≤ B) :
    (∏ p ∈ P,(1+1/(p:ℚ)))*rho^B ≤
      ∏ p ∈ P,wf rho p:=by
  rw [weighted_product_eq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hrho.le hrho1 hB)
    (Finset.prod_nonneg fun p _ => by positivity)
theorem abundance_mul_pow_le_roots {rho:ℚ} {P:Finset ℕ} {B:ℕ}
    (hrho:0 < rho) (hrho1:rho ≤ 1)
    (hB:∑ p ∈ P,(p+1).factorization 3 ≤ B)
    (g:ℕ → ℕ) (β:ℕ → ℚ)
    (hlt:∀ p ∈ P,g p ∈ P → g p < p)
    (hinj:∀ p ∈ P,∀ p' ∈ P,g p ∈ P → g p=g p' → p=p')
    (hβ:∀ p ∈ P,wf rho p ≤ β p)
    (hstep:∀ p ∈ P,g p ∈ P →
      wf rho (g p)*β p ≤ β (g p)) :
    (∏ p ∈ P,(1+1/(p:ℚ)))*rho^B ≤
      ∏ q ∈ P.filter (fun q => g q ∉ P),β q:=by
  exact (abundance_mul_pow_le_weighted_product hrho hrho1 hB).trans
    (weighted_path_bound (wf rho) (weighted_factor_pos hrho)
      g β P hlt hinj hβ hstep)
theorem abundance_le_root_product_div_pow {rho:ℚ} {P:Finset ℕ} {B:ℕ}
    (hrho:0 < rho) (hrho1:rho ≤ 1)
    (hB:∑ p ∈ P,(p+1).factorization 3 ≤ B)
    (g:ℕ → ℕ) (β:ℕ → ℚ)
    (hlt:∀ p ∈ P,g p ∈ P → g p < p)
    (hinj:∀ p ∈ P,∀ p' ∈ P,g p ∈ P → g p=g p' → p=p')
    (hβ:∀ p ∈ P,wf rho p ≤ β p)
    (hstep:∀ p ∈ P,g p ∈ P →
      wf rho (g p)*β p ≤ β (g p)) :
    (∏ p ∈ P,(1+1/(p:ℚ))) ≤
      (∏ q ∈ P.filter (fun q => g q ∉ P),β q)/rho^B:=by
  exact (le_div_iff₀ (pow_pos hrho B)).mpr
    (abundance_mul_pow_le_roots hrho hrho1 hB g β hlt hinj hβ hstep)
theorem abundance_eq_product_ratio {P:Finset ℕ} (hpos:∀ p ∈ P,0 < p) :
    (∏ p ∈ P,(1+1/(p:ℚ))) =
      (∏ p ∈ P,((p:ℚ)+1))/(∏ p ∈ P,(p:ℚ)):=by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast (hpos p hp).ne'
  field_simp
theorem nat_ratio_le_abundance {P:Finset ℕ} {a b:ℕ}
    (hpos:∀ p ∈ P,0 < p) (hb:0 < b)
    (hbound:a*(∏ p ∈ P,p) ≤ b*(∏ p ∈ P,(p+1))) :
    (a:ℚ)/b ≤ ∏ p ∈ P,(1+1/(p:ℚ)):=by
  have hbq:(0:ℚ) < b:=by exact_mod_cast hb
  have hprod:(0:ℚ) < ∏ p ∈ P,(p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast:(a:ℚ)*(∏ p ∈ P,(p:ℚ)) ≤
      (b:ℚ)*(∏ p ∈ P,((p:ℚ)+1)):=by
    have hcast0:((a*(∏ p ∈ P,p):ℕ):ℚ) ≤
        ((b*(∏ p ∈ P,(p+1)):ℕ):ℚ):=by
      exact_mod_cast hbound
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using hcast0
  rw [abundance_eq_product_ratio hpos,div_le_div_iff₀ hbq hprod]
  simpa only [mul_comm] using hcast
end E11Forest
namespace E11Forest
open Finset
theorem successor_growth {c p:ℕ} (hc:c.Prime) (hc2:c ≠ 2)
    (hp:p.Prime) (hp2:p ≠ 2) (hd:c ∣ p+1):2*c ≤ p+1:=by
  have h2:2 ∣ p+1:=by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop:Nat.Coprime 2 c:=(Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)
theorem exists_predecessor (N:Finset ℕ):∃ g:ℕ → ℕ,∀ p:ℕ,g p ∣ p+1 ∧
    (g p=1 → ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c:ℕ,c.Prime → c ≠ 2 → c ∉ N → c ∣ p+1 → g p ≤ c):=by
  have key:∀ p:ℕ,∃ x:ℕ,x ∣ p+1 ∧
      (x=1 → ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∉ N → c ∣ p+1 → x ≤ c):=by
    intro p
    by_cases h:∃ c:ℕ,c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p+1
    · classical
      refine ⟨Nat.find h,(Nat.find_spec h).2.2.2,fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1,(Nat.find_spec h).2.1,(Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc,hc2,hcN,hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1,one_dvd _,fun _ c hc hc2 hcd => ?_,fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c,hc,hc2,hcN,hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c,hc,hc2,hcN,hcd⟩
  exact ⟨fun p => (key p).choose,fun p => (key p).choose_spec⟩
theorem two_three_factorization {m:ℕ} (hm:0 < m)
    (h:∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ m → c=3) :
    ∃ a b:ℕ,m=2^a*3^b:=by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1:m=1
    · exact ⟨0,0,by simp [h1]⟩
    · obtain ⟨p,hp,hpm⟩:=Nat.exists_prime_and_dvd h1
      obtain ⟨k,rfl⟩:=hpm
      have hk0:0 < k:=Nat.pos_of_mul_pos_left hm
      have hklt:k < p*k:=lt_mul_of_one_lt_left hk0 hp.one_lt
      obtain ⟨a,b,hk⟩:=ih k hklt hk0
        (fun c hc hc2 hck => h c hc hc2 (dvd_mul_of_dvd_right hck p))
      by_cases hp2:p=2
      · exact ⟨a+1,b,by rw [hp2,hk]; ring⟩
      · have hp3:p=3:=h p hp hp2 (dvd_mul_right p k)
        exact ⟨a,b+1,by rw [hp3,hk]; ring⟩
end E11Forest
namespace E11Forest
def dp (rho:ℚ) (p:ℕ):ℚ :=
  (if p % 3=2 then (2*(p:ℚ)+2)/(2*(p:ℚ) - 1)
   else ((p:ℚ)+1)/((p:ℚ) - 1)) *
    rho^((p+1).factorization 3)
theorem potential_one_add_le_B {p:ℕ} (hp:2 ≤ p) :
    (1:ℚ)+1/(p:ℚ) ≤ ((p:ℚ)+1)/((p:ℚ) - 1):=by
  have hp':(2:ℚ) ≤ p:=by exact_mod_cast hp
  have h1:(1:ℚ)+1/(p:ℚ)=((p:ℚ)+1)/(p:ℚ):=by
    field_simp
  rw [h1,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem potential_B_anti {p q:ℕ} (hp:2 ≤ p) (hpq:p ≤ q) :
    ((q:ℚ)+1)/((q:ℚ) - 1) ≤
      ((p:ℚ)+1)/((p:ℚ) - 1):=by
  have hp':(2:ℚ) ≤ p:=by exact_mod_cast hp
  have hpq':(p:ℚ) ≤ q:=by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
theorem potential_B_step {c p:ℕ} (hc:2 ≤ c) (hge:2*c ≤ p+1) :
    (1+1/(c:ℚ))*(((p:ℚ)+1)/((p:ℚ) - 1)) ≤
      ((c:ℚ)+1)/((c:ℚ) - 1):=by
  have hc':(2:ℚ) ≤ c:=by exact_mod_cast hc
  have hge':2*(c:ℚ) ≤ (p:ℚ)+1:=by exact_mod_cast hge
  have h1:(1:ℚ)+1/(c:ℚ)=((c:ℚ)+1)/(c:ℚ):=by
    field_simp
  rw [h1,div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  have hprod:(0:ℚ) ≤ ((c:ℚ)+1)*((p:ℚ)+1 - 2*(c:ℚ)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith
theorem weight_le_default {rho:ℚ} (hrho:0 < rho) {p:ℕ} (hp:2 ≤ p) :
    wf rho p ≤ dp rho p:=by
  unfold wf dp
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho.le _)
  split_ifs
  · have hp':(2:ℚ) ≤ p:=by exact_mod_cast hp
    have h1:(1:ℚ)+1/(p:ℚ)=((p:ℚ)+1)/(p:ℚ):=by
      field_simp
    rw [h1,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact potential_one_add_le_B hp
theorem default_le_B {rho:ℚ} (hrho:0 < rho) (hrho1:rho ≤ 1)
    {p:ℕ} (hp:2 ≤ p) :
    dp rho p ≤ ((p:ℚ)+1)/((p:ℚ) - 1):=by
  unfold dp
  have hp':(2:ℚ) ≤ p:=by exact_mod_cast hp
  have hpow:rho^((p+1).factorization 3) ≤ 1:=pow_le_one₀ hrho.le hrho1
  have hBnn:(0:ℚ) ≤ ((p:ℚ)+1)/((p:ℚ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hbase :
      (if p % 3=2 then (2*(p:ℚ)+2)/(2*(p:ℚ) - 1)
       else ((p:ℚ)+1)/((p:ℚ) - 1)) ≤
        ((p:ℚ)+1)/((p:ℚ) - 1):=by
    split_ifs
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · exact le_rfl
  calc _ ≤ ((p:ℚ)+1)/((p:ℚ) - 1) *
        rho^((p+1).factorization 3) :=
      mul_le_mul_of_nonneg_right hbase (pow_nonneg hrho.le _)
    _ ≤ ((p:ℚ)+1)/((p:ℚ) - 1)*1 :=
      mul_le_mul_of_nonneg_left hpow hBnn
    _=_:=mul_one _
theorem potential_successor_growth_mod_three {c p:ℕ}
    (hc:c.Prime) (hc2:c ≠ 2) (hc3:c % 3=2)
    (hp:p.Prime) (hp2:p ≠ 2) (hcp:c ∣ p+1):4*c ≤ p+1:=by
  have h2c:2*c ∣ p+1:=by
    have hodd:2 ∣ p+1:=by
      have:=Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd
      hodd hcp
  obtain ⟨k,hk⟩:=h2c
  have hk0:k ≠ 0:=by rintro rfl; simp at hk
  have hk1:k ≠ 1:=by
    rintro rfl
    have hc5:5 ≤ c:=by have:=hc.two_le; omega
    have h3:3 ∣ p:=by omega
    have hp3:p=3 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
    omega
  have hk2:2 ≤ k:=by omega
  nlinarith
theorem default_step {rho:ℚ} (hrho:0 < rho) (hrho1:rho ≤ 1)
    {c p:ℕ} (hc:c.Prime) (hc2:c ≠ 2) (hp:p.Prime) (hp2:p ≠ 2)
    (hcp:c ∣ p+1) :
    wf rho c*dp rho p ≤ dp rho c:=by
  have hbp:=default_le_B hrho hrho1 hp.two_le
  have hw0:(0:ℚ) ≤ wf rho c:=(weighted_factor_pos hrho c).le
  calc wf rho c*dp rho p
      ≤ wf rho c*(((p:ℚ)+1)/((p:ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left hbp hw0
    _=((1+1/(c:ℚ))*(((p:ℚ)+1)/((p:ℚ) - 1))) *
          rho^((c+1).factorization 3):=by unfold wf; ring
    _ ≤ dp rho c:=by
        unfold dp
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho.le _)
        split_ifs with hmod
        · have h4c:=potential_successor_growth_mod_three hc hc2 hmod hp hp2 hcp
          have hge:4*c - 1 ≤ p:=by omega
          have hc2':2 ≤ c:=hc.two_le
          have h4c2:2 ≤ 4*c - 1:=by omega
          have hanti:=potential_B_anti h4c2 hge
          have h1c:(0:ℚ) ≤ 1+1/(c:ℚ):=by positivity
          have hmul:=mul_le_mul_of_nonneg_left hanti h1c
          have hc':(2:ℚ) ≤ c:=by exact_mod_cast hc2'
          have hcast:((4*c - 1:ℕ):ℚ)=4*(c:ℚ) - 1:=by
            rw [Nat.cast_sub (by omega:1 ≤ 4*c)]
            push_cast
            ring
          rw [hcast] at hmul
          have hid:(1+1/(c:ℚ)) *
              ((4*(c:ℚ) - 1+1)/(4*(c:ℚ) - 1 - 1)) =
              (2*(c:ℚ)+2)/(2*(c:ℚ) - 1):=by
            have h1:(4*(c:ℚ) - 1 - 1) =
                2*(2*(c:ℚ) - 1):=by ring
            have h2:(4*(c:ℚ) - 1+1)=4*(c:ℚ):=by ring
            rw [h1,h2]
            have hc0:(c:ℚ) ≠ 0:=by linarith
            have hd0:2*(c:ℚ) - 1 ≠ 0:=by linarith
            field_simp
            ring
          linarith
        · exact potential_B_step hc.two_le (successor_growth hc hc2 hp hp2 hcp)
theorem default_le_one_of_lower_bound {rho:ℚ}
    (hrho:0 < rho) (hrho1:rho ≤ 1) {L q:ℕ}
    (hL:2 ≤ L) (hLq:L ≤ q) (hv:1 ≤ (q+1).factorization 3)
    (hthreshold:(2*(L:ℚ)+2)*rho ≤ 2*(L:ℚ) - 1) :
    dp rho q ≤ 1:=by
  have h3:3 ∣ q+1:=Nat.dvd_of_factorization_pos (by omega)
  have hmod:q % 3=2:=by omega
  have hL':(2:ℚ) ≤ L:=by exact_mod_cast hL
  have hLq':(L:ℚ) ≤ q:=by exact_mod_cast hLq
  have hpow:rho^((q+1).factorization 3) ≤ rho:=by
    simpa using pow_le_pow_of_le_one hrho.le hrho1 hv
  have htail:(2*(q:ℚ)+2)*rho ≤ 2*(q:ℚ) - 1:=by
    have hprod:(0:ℚ) ≤ ((q:ℚ) - L)*(1 - rho) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  unfold dp
  rw [if_pos hmod]
  calc (2*(q:ℚ)+2)/(2*(q:ℚ) - 1) *
        rho^((q+1).factorization 3)
      ≤ (2*(q:ℚ)+2)/(2*(q:ℚ) - 1)*rho :=
        mul_le_mul_of_nonneg_left hpow (div_nonneg (by linarith) (by linarith))
    _ ≤ 1:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
      simpa using htail
end E11Forest
namespace E11Forest
open Finset
theorem outside_core_sum_budget {R core:Finset ℕ} {f:ℕ → ℕ}
    {spent tokens:ℕ} (hcore:core ⊆ R)
    (hbudget:(∑ p ∈ R,f p) ≤ spent+tokens)
    (hspent:spent ≤ ∑ p ∈ core,f p) :
    (∑ p ∈ R \ core,f p) ≤ tokens:=by
  have hsplit:(∑ p ∈ R \ core,f p)+(∑ p ∈ core,f p) =
      ∑ p ∈ R,f p:=sum_sdiff hcore
  omega
theorem outside_core_sum_bound {R core:Finset ℕ} {f:ℕ → ℕ}
    {spent tokens:ℕ} (hcore:core ⊆ R)
    (hbudget:(∑ p ∈ R,f p) ≤ spent+tokens)
    (hspent:spent ≤ ∑ p ∈ core,f p)
    {p:ℕ} (hp:p ∈ R) (hpnot:p ∉ core):f p ≤ tokens:=by
  have hsingle:f p ≤ ∑ q ∈ R \ core,f q :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hp,hpnot⟩)
  exact hsingle.trans (outside_core_sum_budget hcore hbudget hspent)
theorem outside_core_valuation_budget {R core:Finset ℕ}
    {q spent tokens:ℕ} (hcore:core ⊆ R) (hq:q.Prime)
    (hbudget:(∑ p ∈ R,(p+1).factorization q) ≤ spent+tokens)
    (hspent:q^spent ∣ ∏ p ∈ core,(p+1)) :
    (∑ p ∈ R \ core,(p+1).factorization q) ≤ tokens:=by
  have hprod:(∏ p ∈ core,(p+1)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero p)
  have hcoreval:spent ≤ ∑ p ∈ core,(p+1).factorization q:=by
    have hv:=(hq.pow_dvd_iff_le_factorization hprod).mp hspent
    rwa [Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)] at hv
  exact outside_core_sum_budget hcore hbudget hcoreval
theorem outside_core_valuation_bound {R core:Finset ℕ}
    {q spent tokens:ℕ} (hcore:core ⊆ R) (hq:q.Prime)
    (hbudget:(∑ p ∈ R,(p+1).factorization q) ≤ spent+tokens)
    (hspent:q^spent ∣ ∏ p ∈ core,(p+1))
    {p:ℕ} (hp:p ∈ R) (hpnot:p ∉ core) :
    (p+1).factorization q ≤ tokens:=by
  have hsingle:(p+1).factorization q ≤
      ∑ r ∈ R \ core,(r+1).factorization q :=
    single_le_sum (f:=fun r => (r+1).factorization q)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hp,hpnot⟩)
  exact hsingle.trans (outside_core_valuation_budget hcore hq hbudget hspent)
theorem outside_core_three_pow_not_dvd (R core:Finset ℕ) (b spent tokens:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    (hcore:core ⊆ R) (hspent:3^spent ∣ ∏ q ∈ core,(q+1))
    (htokens:spent+tokens=7)
    {p:ℕ} (hp:p ∈ R) (hpnot:p ∉ core) :
    ¬3^(tokens+1) ∣ p+1:=by
  have hbudget:(∑ q ∈ R,(q+1).factorization 3) ≤ spent+tokens:=by
    rw [htokens]
    exact three_budget R b hR hdiv
  have hv:=outside_core_valuation_bound hcore Nat.prime_three hbudget hspent hp hpnot
  intro hpow
  have hlarge:tokens+1 ≤ (p+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization
    (Nat.succ_ne_zero p)).mp hpow
  omega
theorem absent_prime_not_supplier (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q p:ℕ} (hq:q.Prime) (hq2:q ≠ 2) (hq3:q ≠ 3)
    (hqnot:q ∉ R) (hp:p ∈ R):¬q ∣ p+1:=by
  intro hd
  exact hqnot (supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hq hq2 hq3 hd)
theorem owned_prime_not_supplier (R:Finset ℕ) (b:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    {q owner p:ℕ} (hq:q.Prime) (hq2:q ≠ 2) (hq3:q ≠ 3)
    (howner:owner ∈ R) (howned:q ∣ owner+1)
    (hp:p ∈ R) (hne:p ≠ owner):¬q ∣ p+1:=by
  have hqR:=supplier_closed R b (fun r hr => (hR r hr).1) hdiv
    howner hq hq2 hq3 howned
  intro hd
  exact hne (supplier_unique R b hR hdiv hqR hp howner hd howned)
end E11Forest
namespace E11Forest
structure CaseContext (R:Finset ℕ) (forbid core noSupplier:List ℕ)
    (tokens:ℕ):Prop where
  primes:∀ p ∈ R,p.Prime ∧ p ≠ 2
  absent:∀ p ∈ R,p ∉ forbid
  closed:∀ p ∈ R,∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → q ∈ R
  noSquare:∀ p ∈ R,∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → ¬q^2 ∣ p+1
  noUsed:∀ p ∈ R,∀ s ∈ core,∀ q:ℕ,
    q.Prime → q ≠ 2 → q ≠ 3 → q ∣ s+1 → p ≠ s → ¬q ∣ p+1
  noHighThree:∀ p ∈ R,p ∉ core → ¬3^(tokens+1) ∣ p+1
  noSupplied:∀ p ∈ R,∀ q ∈ noSupplier,¬q ∣ p+1
def vertexWitnessValid (c p:ℕ) (allowed forbid core noSupplier:List ℕ)
    (tokens:ℕ) (w:ℕ × ℕ × ℕ):Bool :=
  if w.1=0 then decide (p ∈ allowed)
  else if w.1=1 then decide (1 < w.2.1 ∧ w.2.1 < p ∧ p % w.2.1=0)
  else if w.1=2 then decide (p ∈ forbid)
  else if w.1=3 then decide (w.2.1 ∈ forbid ∧ w.2.1.Prime ∧
    w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧ (p+1) % w.2.1=0)
  else if w.1=4 then decide (w.2.1.Prime ∧ w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧
    w.2.1 < c ∧ (p+1) % w.2.1=0)
  else if w.1=5 then decide (w.2.1.Prime ∧ w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧
    (p+1) % (w.2.1^2)=0)
  else if w.1=6 then decide (w.2.2 ∈ core ∧ w.2.1.Prime ∧
    w.2.1 ≠ 2 ∧ w.2.1 ≠ 3 ∧ (w.2.2+1) % w.2.1=0 ∧
    p ≠ w.2.2 ∧ (p+1) % w.2.1=0)
  else if w.1=7 then decide (p ∉ core ∧ (p+1) % (3^(tokens+1))=0)
  else if w.1=8 then decide (w.2.1 ∈ noSupplier ∧ (p+1) % w.2.1=0)
  else false
theorem vertex_witness_sound {R:Finset ℕ} {forbid core noSupplier:List ℕ}
    {tokens c p:ℕ} {allowed:List ℕ} {w:ℕ × ℕ × ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) (hp:p ∈ R)
    (hleast:∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q)
    (hv:vertexWitnessValid c p allowed forbid core noSupplier tokens w=true) :
    p ∈ allowed:=by
  unfold vertexWitnessValid at hv
  split_ifs at hv with h0 h1 h2 h3 h4 h5 h6 h7 h8
  · exact of_decide_eq_true hv
  · have hd:=of_decide_eq_true hv
    have hdiv:w.2.1 ∣ p:=Nat.dvd_of_mod_eq_zero hd.2.2
    rcases (ctx.primes p hp).1.eq_one_or_self_of_dvd w.2.1 hdiv with he | he <;> omega
  · exact False.elim (ctx.absent p hp (of_decide_eq_true hv))
  · have hd:=of_decide_eq_true hv
    have hqR:=ctx.closed p hp w.2.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2)
    exact False.elim (ctx.absent w.2.1 hqR hd.1)
  · have hd:=of_decide_eq_true hv
    have hle:=hleast w.2.1 hd.1 hd.2.1 hd.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2)
    omega
  · have hd:=of_decide_eq_true hv
    exact False.elim (ctx.noSquare p hp w.2.1 hd.1 hd.2.1 hd.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2))
  · have hd:=of_decide_eq_true hv
    exact False.elim (ctx.noUsed p hp w.2.2 hd.1 w.2.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2.1) hd.2.2.2.2.2.1
      (Nat.dvd_of_mod_eq_zero hd.2.2.2.2.2.2))
  · have hd:=of_decide_eq_true hv
    exact False.elim (ctx.noHighThree p hp hd.1 (Nat.dvd_of_mod_eq_zero hd.2))
  · have hd:=of_decide_eq_true hv
    exact False.elim (ctx.noSupplied p hp w.2.1 hd.1 (Nat.dvd_of_mod_eq_zero hd.2))
theorem absent_of_vertex_witness {R:Finset ℕ} {forbid core noSupplier:List ℕ}
    {tokens p:ℕ} {w:ℕ × ℕ × ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens)
    (hv:vertexWitnessValid 0 p [] forbid core noSupplier tokens w=true):p ∉ R:=by
  intro hp
  have hm:=vertex_witness_sound ctx hp (fun _ _ _ _ _ => Nat.zero_le _) hv
  exact List.not_mem_nil hm
def allEdgeWitnesses (c:ℕ) (allowed forbid core noSupplier:List ℕ)
    (tokens:ℕ) (wits:List (ℕ × ℕ × ℕ)):Bool :=
  (List.range wits.length).all (fun i =>
    vertexWitnessValid c (2*(i+1)*c - 1) allowed forbid core noSupplier tokens
      (wits.getD i (0,0,0)))
theorem child_cases_of_witnesses {R:Finset ℕ} {forbid core noSupplier:List ℕ}
    {tokens c p:ℕ} {allowed:List ℕ} {wits:List (ℕ × ℕ × ℕ)}
    (ctx:CaseContext R forbid core noSupplier tokens)
    (hdec:allEdgeWitnesses c allowed forbid core noSupplier tokens wits=true)
    (hp:p ∈ R) (hcp:c ∣ p+1) (hc:c.Prime) (hc2:c ≠ 2)
    (hleast:∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) :
    p ∈ allowed ∨ 2*(wits.length+1)*c - 1 ≤ p:=by
  have h2c:2*c ∣ p+1:=by
    have hodd:2 ∣ p+1:=by
      have:=Nat.odd_iff.mp ((ctx.primes p hp).1.odd_of_ne_two (ctx.primes p hp).2)
      omega
    exact ((Nat.coprime_primes Nat.prime_two hc).mpr hc2.symm).mul_dvd_of_dvd_of_dvd
      hodd hcp
  obtain ⟨k,hk⟩:=h2c
  have hk1:1 ≤ k:=by
    rcases k with _ | k
    · simp at hk
    · omega
  by_cases hkm:k - 1 < wits.length
  · left
    have hpeq:p=2*((k - 1)+1)*c - 1:=by
      have:2*((k - 1)+1)*c=2*c*k:=by
        rw [Nat.sub_add_cancel hk1]
        ring
      omega
    have hv:=(List.all_eq_true.mp hdec) (k - 1) (List.mem_range.mpr hkm)
    rw [← hpeq] at hv
    exact vertex_witness_sound ctx hp hleast hv
  · right
    have hkle:wits.length+1 ≤ k:=by omega
    have:2*(wits.length+1)*c ≤ 2*c*k:=by nlinarith
    omega
end E11Forest
namespace E11Forest
open scoped BigOperators
theorem case_context_of_divisibility (R:Finset ℕ) (b:ℕ)
    (forbid core noSupplier:List ℕ) (spent tokens:ℕ)
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    (hforbid:∀ p ∈ forbid,p ∉ R)
    (hcore:core.toFinset ⊆ R)
    (hspent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1))
    (htokens:spent+tokens=7)
    (hnoSupplier:∀ p ∈ R,∀ q ∈ noSupplier,¬q ∣ p+1) :
    CaseContext R forbid core noSupplier tokens:=by
  refine ⟨fun p hp => ⟨(hR p hp).1,(hR p hp).2.1⟩,
    fun p hp hpf => hforbid p hpf hp,?_,?_,?_,?_,hnoSupplier⟩
  · intro p hp q hq hq2 hq3 hd
    exact supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hq hq2 hq3 hd
  · intro p hp q hq hq2 hq3 hpow
    have hqd:q ∣ p+1:=dvd_trans (dvd_pow_self q (by decide:2 ≠ 0)) hpow
    have hqR:=supplier_closed R b (fun r hr => (hR r hr).1) hdiv
      hp hq hq2 hq3 hqd
    exact supplier_squarefree R b hR hdiv hqR hp hpow
  · intro p hp s hs q hq hq2 hq3 hqs hne
    have hsR:s ∈ R:=hcore (by simpa using hs)
    exact owned_prime_not_supplier R b hR hdiv hq hq2 hq3 hsR hqs hp hne
  · intro p hp hpnot
    exact outside_core_three_pow_not_dvd R core.toFinset b spent tokens
      hR hdiv hcore hspent htokens hp (by simpa using hpnot)
theorem context_extend_absent {R:Finset ℕ} {forbid core noSupplier:List ℕ}
    {tokens p:ℕ} (ctx:CaseContext R forbid core noSupplier tokens) (hp:p ∉ R) :
    CaseContext R (p :: forbid) core noSupplier tokens:=by
  refine ⟨ctx.primes,?_,ctx.closed,ctx.noSquare,ctx.noUsed,ctx.noHighThree,
    ctx.noSupplied⟩
  intro q hq hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · subst q
    exact hp hq
  · exact ctx.absent q hq hmem
def absenceDAGValid (forbid core noSupplier:List ℕ) (tokens:ℕ) :
    List (ℕ × (ℕ × ℕ × ℕ)) → Bool
  | [] => true
  | (p,w) :: rest =>
      vertexWitnessValid 0 p [] forbid core noSupplier tokens w &&
        absenceDAGValid (p :: forbid) core noSupplier tokens rest
def absenceDAGForbid (forbid:List ℕ):List (ℕ × (ℕ × ℕ × ℕ)) → List ℕ
  | [] => forbid
  | (p,_) :: rest => absenceDAGForbid (p :: forbid) rest
theorem absence_dag_sound {R:Finset ℕ} {forbid core noSupplier:List ℕ}
    {tokens:ℕ} {dag:List (ℕ × (ℕ × ℕ × ℕ))}
    (ctx:CaseContext R forbid core noSupplier tokens)
    (hv:absenceDAGValid forbid core noSupplier tokens dag=true) :
    CaseContext R (absenceDAGForbid forbid dag) core noSupplier tokens:=by
  induction dag generalizing forbid with
  | nil =>
      exact ctx
  | cons entry rest ih =>
      obtain ⟨p,w⟩:=entry
      simp only [absenceDAGValid,Bool.and_eq_true] at hv
      exact ih (context_extend_absent ctx (absent_of_vertex_witness ctx hv.1)) hv.2
end E11Forest
namespace E11Forest
theorem v3_eq_of_mul {p u e:ℕ} (he:p+1=u*3^e) (hu:¬3 ∣ u) :
    (p+1).factorization 3=e:=by
  have hu0:u ≠ 0:=by
    intro hzero
    exact hu (hzero ▸ dvd_zero 3)
  rw [he,Nat.factorization_mul hu0 (by positivity),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu,Nat.prime_three.factorization_pow]
  simp
theorem potential_step_from_cut {rho:ℚ} {beta:ℕ → ℚ} {c p cut:ℕ}
    (hrho:0 < rho) (hrho1:rho ≤ 1) (hp:2 ≤ p) (hcut:2 ≤ cut)
    (hle:cut ≤ p) (hbeta:beta p ≤ dp rho p)
    (hnumeric:wf rho c*(((cut:ℚ)+1)/((cut:ℚ) - 1)) ≤ beta c) :
    wf rho c*beta p ≤ beta c:=by
  have hup:=hbeta.trans ((default_le_B hrho hrho1 hp).trans (potential_B_anti hcut hle))
  exact (mul_le_mul_of_nonneg_left hup (weighted_factor_pos hrho c).le).trans hnumeric
theorem potential_step_default {rho:ℚ} {beta:ℕ → ℚ} {c p:ℕ}
    (hrho:0 < rho) (hrho1:rho ≤ 1)
    (hc:c.Prime) (hc2:c ≠ 2) (hp:p.Prime) (hp2:p ≠ 2)
    (hcp:c ∣ p+1) (hbeta:beta p ≤ dp rho p)
    (hdefault:beta c=dp rho c) :
    wf rho c*beta p ≤ beta c:=by
  rw [hdefault]
  exact (mul_le_mul_of_nonneg_left hbeta (weighted_factor_pos hrho c).le).trans
    (default_step hrho hrho1 hc hc2 hp hp2 hcp)
theorem smooth_of_two_three {p a b:ℕ} (he:p+1=2^a*3^b) :
    ∀ q:ℕ,q.Prime → q ≠ 2 → q ∣ p+1 → q=3:=by
  intro q hq hq2 hd
  rw [he] at hd
  rcases hq.dvd_mul.mp hd with h2 | h3
  · have hqeq:=(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
    exact False.elim (hq2 hqeq)
  · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h3)
end E11Forest
namespace E11Forest
open Finset
theorem forest_upper_of_facts {B:ℕ} {R:Finset ℕ}
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hclosed:∀ c:ℕ,c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ R,c ∣ p+1 → c ∈ R)
    (hunique:∀ c:ℕ,c.Prime → c ≠ 2 → c ≠ 3 →
      ∀ p ∈ R,∀ q ∈ R,c ∣ p+1 → c ∣ q+1 → p=q)
    (hbudget:∑ p ∈ R,(p+1).factorization 3 ≤ B)
    (rho:ℚ) (hrho:0 < rho) (hrho1:rho ≤ 1) (beta:ℕ → ℚ)
    (hmajor:∀ p ∈ R,wf rho p ≤ beta p)
    (hstep:∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c) :
    ∃ L:Finset ℕ,L ⊆ R ∧
      (∀ p ∈ L,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) ∧
      (∀ p ∈ R,(∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) → p ∈ L) ∧
      (∏ p ∈ R,(1+1/(p:ℚ)))*rho^B ≤ ∏ p ∈ L,beta p:=by
  classical
  obtain ⟨g,hg⟩:=exists_predecessor ({3}:Finset ℕ)
  have hg1 (p:ℕ) (_hp:p ∈ R) (h:g p ∈ R):g p ≠ 1:=by
    intro he
    have hprime:=(hR (g p) h).1
    exact Nat.not_prime_one (he ▸ hprime)
  have hgR (p:ℕ) (hp:p ∈ R) (h:g p ≠ 1):g p ∈ R:=by
    have hc:=(hg p).2.2.1 h
    exact hclosed (g p) hc.1 hc.2.1 (by simpa using hc.2.2) p hp (hg p).1
  have hpath:=weighted_path_bound (wf rho) (weighted_factor_pos hrho) g beta R
    (fun p hp h => by
      have hc:=(hg p).2.2.1 (hg1 p hp h)
      have hge:=successor_growth hc.1 hc.2.1 (hR p hp).1 (hR p hp).2.1 (hg p).1
      have hc2:=hc.1.two_le
      omega)
    (fun p hp q hq h he => by
      have hc:=(hg p).2.2.1 (hg1 p hp h)
      exact hunique (g p) hc.1 hc.2.1 (by simpa using hc.2.2)
        p hp q hq (hg p).1 (he ▸ (hg q).1))
    hmajor
    (fun p hp h => hstep p hp (g p) h (hg p).1
      (fun q hq hq2 hq3 hd => (hg p).2.2.2 q hq hq2 (by simpa using hq3) hd))
  refine ⟨R.filter (fun p => g p ∉ R),filter_subset _ _,?_,?_,?_⟩
  · intro p hp c hc hc2 hd
    obtain ⟨hpR,hgnot⟩:=mem_filter.mp hp
    have he:g p=1:=by
      by_contra h
      exact hgnot (hgR p hpR h)
    exact mem_singleton.mp ((hg p).2.1 he c hc hc2 hd)
  · intro p hp hroot
    apply mem_filter.mpr ⟨hp,?_⟩
    intro hgp
    have hc:=(hg p).2.2.1 (hg1 p hp hgp)
    have he:=hroot (g p) hc.1 hc.2.1 (hg p).1
    exact hc.2.2 (by simp [he])
  · exact (abundance_mul_pow_le_weighted_product hrho hrho1 hbudget).trans hpath
theorem forest_upper_of_divisibility {b:ℕ} {R:Finset ℕ}
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    (rho:ℚ) (hrho:0 < rho) (hrho1:rho ≤ 1) (beta:ℕ → ℚ)
    (hmajor:∀ p ∈ R,wf rho p ≤ beta p)
    (hstep:∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c) :
    ∃ L:Finset ℕ,L ⊆ R ∧
      (∀ p ∈ L,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) ∧
      (∀ p ∈ R,(∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) → p ∈ L) ∧
      (∏ p ∈ R,(1+1/(p:ℚ)))*rho^7 ≤ ∏ p ∈ L,beta p:=by
  apply forest_upper_of_facts hR
    (fun c hc hc2 hc3 p hp hd =>
      supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hc hc2 hc3 hd)
    (fun c hc hc2 hc3 p hp q hq hd he =>
      supplier_unique R b hR hdiv
        (supplier_closed R b (fun r hr => (hR r hr).1) hdiv hp hc hc2 hc3 hd)
        hp hq hd he)
    (three_budget R b hR hdiv) rho hrho hrho1 beta hmajor hstep
theorem contradiction_of_root_cap {b:ℕ} {R:Finset ℕ}
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    (hlower:1601*(∏ p ∈ R,p) ≤ 1000*(∏ p ∈ R,(p+1)))
    (rho:ℚ) (hrho:0 < rho) (hrho1:rho ≤ 1) (beta:ℕ → ℚ)
    (hmajor:∀ p ∈ R,wf rho p ≤ beta p)
    (hstep:∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c)
    (hcap:∀ L:Finset ℕ,L ⊆ R →
      (∀ p ∈ L,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      (∏ p ∈ L,beta p) < (1601/1000:ℚ)*rho^7):False:=by
  obtain ⟨L,hLR,hleaf,_hcomplete,hupper⟩ :=
    forest_upper_of_divisibility hR hdiv rho hrho hrho1 beta hmajor hstep
  have hlowerq:(1601/1000:ℚ) ≤ ∏ p ∈ R,(1+1/(p:ℚ)) :=
    nat_ratio_le_abundance (fun p hp => (hR p hp).1.pos) (by decide) hlower
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hlowerq
    (pow_nonneg hrho.le 7)).trans hupper)) (hcap L hLR hleaf)
end E11Forest
namespace E11Forest
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem prod_le_prod_filter_pos {S F:Finset ℕ} {f:ℕ → ℚ}
    (hf0:∀ x ∈ S,0 ≤ f x) (hle1:∀ x ∈ S,x ∉ F → f x ≤ 1)
    (hF1:∀ x ∈ F,1 ≤ f x) :
    ∏ x ∈ S,f x ≤ ∏ x ∈ F,f x:=by
  have h1:∏ x ∈ S,f x=(∏ x ∈ S ∩ F,f x)*(∏ x ∈ S \ F,f x):=by
    rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2)]
    congr 1; ext x; simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]; tauto
  have h2:∏ x ∈ S \ F,f x ≤ 1 :=
    Finset.prod_le_one (fun x hx => hf0 x (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hle1 x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
  have h3:∏ x ∈ S ∩ F,f x ≤ ∏ x ∈ F,f x:=by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right:S ∩ F ⊆ F)]
    have hnn:0 ≤ ∏ x ∈ S ∩ F,f x :=
      Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
    have hge1:1 ≤ ∏ x ∈ F \ (S ∩ F),f x :=
      Finset.one_le_prod fun x hx => hF1 x (Finset.mem_sdiff.mp hx).1
    nlinarith
  have hnn:0 ≤ ∏ x ∈ S ∩ F,f x :=
    Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_inter.mp hx).1
  rw [h1]
  calc (∏ x ∈ S ∩ F,f x)*(∏ x ∈ S \ F,f x)
      ≤ (∏ x ∈ S ∩ F,f x)*1:=mul_le_mul_of_nonneg_left h2 hnn
    _=∏ x ∈ S ∩ F,f x:=mul_one _
    _ ≤ ∏ x ∈ F,f x:=h3
theorem prod_le_mandatory_mul_optional {S G F:Finset ℕ} {f:ℕ → ℚ}
    (hG:G ⊆ S) (hf0:∀ x ∈ S,0 ≤ f x)
    (hle1:∀ x ∈ S,x ∉ G → x ∉ F → f x ≤ 1)
    (hF1:∀ x ∈ F \ G,1 ≤ f x) :
    ∏ x ∈ S,f x ≤ (∏ x ∈ G,f x)*(∏ x ∈ F \ G,f x):=by
  have hrest:∏ x ∈ S \ G,f x ≤ ∏ x ∈ F \ G,f x:=by
    apply prod_le_prod_filter_pos
    · intro x hx
      exact hf0 x (Finset.mem_sdiff.mp hx).1
    · intro x hx hnot
      obtain ⟨hxS,hxG⟩:=Finset.mem_sdiff.mp hx
      exact hle1 x hxS hxG (fun hxF => hnot (Finset.mem_sdiff.mpr ⟨hxF,hxG⟩))
    · exact hF1
  have hG0:0 ≤ ∏ x ∈ G,f x :=
    Finset.prod_nonneg fun x hx => hf0 x (hG hx)
  calc ∏ x ∈ S,f x=(∏ x ∈ S \ G,f x)*(∏ x ∈ G,f x) :=
      (Finset.prod_sdiff hG).symm
    _ ≤ (∏ x ∈ F \ G,f x)*(∏ x ∈ G,f x) :=
      mul_le_mul_of_nonneg_right hrest hG0
    _=(∏ x ∈ G,f x)*(∏ x ∈ F \ G,f x):=mul_comm _ _
theorem mersenne_small_seventeen {q k:ℕ} (hq:q.Prime)
    (hk:q+1=2^k) (hlt:q < 131071) :
    q=3 ∨ q=7 ∨ q=31 ∨ q=127 ∨ q=8191:=by
  have hk17:k < 17:=by
    by_contra h
    have:2^17 ≤ 2^k:=Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)
theorem mersenne_product_bound (β:ℕ → ℚ) (L:Finset ℕ)
    (hLp:∀ q ∈ L,q.Prime)
    (hL3:∀ q ∈ L,q ≠ 3) (hL7:∀ q ∈ L,q ≠ 7)
    (hLm:∀ q ∈ L,∃ k,q+1=2^k)
    (hLβ:∀ q ∈ L,0 < β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ) - 1))
    (h31:1 ≤ β 31) (h127:1 ≤ β 127) (h8191:1 ≤ β 8191) :
    ∏ q ∈ L,β q ≤ β 31*β 127*β 8191*(32768/32767):=by
  classical
  have hsplit:=Finset.prod_filter_mul_prod_filter_not L (fun q => q < 131071) β
  have hsmall:∏ q ∈ L.filter (fun q => q < 131071),β q ≤
      β 31*β 127*β 8191:=by
    have hsub:L.filter (fun q => q < 131071) ⊆ ({31,127,8191}:Finset ℕ):=by
      intro q hq
      obtain ⟨hqL,hlt⟩:=Finset.mem_filter.mp hq
      obtain ⟨k,hk⟩:=hLm q hqL
      rcases mersenne_small_seventeen (hLp q hqL) hk hlt with h | h | h | h | h
      · exact (hL3 q hqL h).elim
      · exact (hL7 q hqL h).elim
      · simp [h]
      · simp [h]
      · simp [h]
    have h:=Finset.prod_le_prod_of_subset_of_one_le (f:=β) hsub
      (fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le) (fun q hq _ => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact h31
        · exact h127
        · exact h8191)
    have heq:∏ q ∈ ({31,127,8191}:Finset ℕ),β q =
        β 31*β 127*β 8191:=by
      rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
      ring
    rwa [heq] at h
  have htail:∏ q ∈ L.filter (fun q => ¬ q < 131071),β q ≤ 32768/32767:=by
    have hmemT:∀ q ∈ L.filter (fun q => ¬ q < 131071),q ∈ L ∧ 131071 ≤ q:=by
      intro q hq
      obtain ⟨hqL,hqge⟩:=Finset.mem_filter.mp hq
      exact ⟨hqL,by omega⟩
    have hle:∏ q ∈ L.filter (fun q => ¬ q < 131071),β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 131071),(((q:ℚ)+1)/((q:ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb:=tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k,hk⟩:=hLm q (hmemT q hq).1
        obtain ⟨k',hk'⟩:=hLm q' (hmemT q' hq').1
        have hkk:k < k':=by
          by_contra hcon
          have:2^k' ≤ 2^k:=Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have:2^(k+1) ≤ 2^k':=Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · have h31':(0:ℚ) ≤ β 31:=le_trans (by norm_num) h31
    have h127':(0:ℚ) ≤ β 127:=le_trans (by norm_num) h127
    have h8191':(0:ℚ) ≤ β 8191:=le_trans (by norm_num) h8191
    positivity
theorem root_product_bound (β:ℕ → ℚ) (L G F3:Finset ℕ)
    (hLp:∀ q ∈ L,q.Prime)
    (hL3:∀ q ∈ L,q ≠ 3) (hL7:∀ q ∈ L,q ≠ 7)
    (hLleaf:∀ q ∈ L,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hLβ:∀ q ∈ L,0 < β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ) - 1))
    (hG:G ⊆ L.filter (fun q => 3 ∣ q+1))
    (hle1:∀ q ∈ L,3 ∣ q+1 → q ∉ G → q ∉ F3 → β q ≤ 1)
    (hF1:∀ q ∈ F3 \ G,1 ≤ β q)
    (h31:1 ≤ β 31) (h127:1 ≤ β 127) (h8191:1 ≤ β 8191) :
    ∏ q ∈ L,β q ≤
      (∏ q ∈ G,β q)*(∏ q ∈ F3 \ G,β q) *
        β 31*β 127*β 8191*(32768/32767):=by
  classical
  let L3:=L.filter (fun q => 3 ∣ q+1)
  let LM:=L.filter (fun q => ¬ 3 ∣ q+1)
  have hsplit:∏ q ∈ L,β q=(∏ q ∈ L3,β q)*(∏ q ∈ LM,β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β).symm
  have hthree:∏ q ∈ L3,β q ≤ (∏ q ∈ G,β q)*(∏ q ∈ F3 \ G,β q):=by
    apply prod_le_mandatory_mul_optional hG
    · intro q hq
      exact (hLβ q (Finset.mem_filter.mp hq).1).1.le
    · intro q hq hqG hqF
      obtain ⟨hqL,hq3⟩:=Finset.mem_filter.mp hq
      exact hle1 q hqL hq3 hqG hqF
    · exact hF1
  have hMmers:∀ q ∈ LM,∃ k,q+1=2^k:=by
    intro q hq
    obtain ⟨hqL,hq3⟩:=Finset.mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    exact hq3 ((hLleaf q hqL c hc hc2 hcd) ▸ hcd)
  have hM:∏ q ∈ LM,β q ≤ β 31*β 127*β 8191*(32768/32767) :=
    mersenne_product_bound β LM
      (fun q hq => hLp q (Finset.mem_filter.mp hq).1)
      (fun q hq => hL3 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hL7 q (Finset.mem_filter.mp hq).1)
      hMmers (fun q hq => hLβ q (Finset.mem_filter.mp hq).1) h31 h127 h8191
  have hM0:(0:ℚ) ≤ ∏ q ∈ LM,β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  have hG0:(0:ℚ) ≤ ∏ q ∈ G,β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp (hG hq)).1).1.le
  have hF0:(0:ℚ) ≤ ∏ q ∈ F3 \ G,β q :=
    Finset.prod_nonneg fun q hq => le_trans (by norm_num) (hF1 q hq)
  calc ∏ q ∈ L,β q=(∏ q ∈ L3,β q)*(∏ q ∈ LM,β q):=hsplit
    _ ≤ ((∏ q ∈ G,β q)*(∏ q ∈ F3 \ G,β q)) *
        (β 31*β 127*β 8191*(32768/32767)) :=
      mul_le_mul hthree hM hM0 (mul_nonneg hG0 hF0)
    _=_:=by ring
theorem root_product_bound_no_mandatory (β:ℕ → ℚ) (L F3:Finset ℕ)
    (hLp:∀ q ∈ L,q.Prime)
    (hL3:∀ q ∈ L,q ≠ 3) (hL7:∀ q ∈ L,q ≠ 7)
    (hLleaf:∀ q ∈ L,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hLβ:∀ q ∈ L,0 < β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ) - 1))
    (hle1:∀ q ∈ L,3 ∣ q+1 → q ∉ F3 → β q ≤ 1)
    (hF1:∀ q ∈ F3,1 ≤ β q)
    (h31:1 ≤ β 31) (h127:1 ≤ β 127) (h8191:1 ≤ β 8191) :
    ∏ q ∈ L,β q ≤
      (∏ q ∈ F3,β q)*β 31*β 127*β 8191*(32768/32767):=by
  simpa using root_product_bound β L ∅ F3 hLp hL3 hL7 hLleaf hLβ
    (Finset.empty_subset _) (fun q hq hq3 _ hqF => hle1 q hq hq3 hqF)
    (by simpa using hF1) h31 h127 h8191
end E11Forest
namespace E11Forest
theorem three_root_small_classification {q:ℕ} (hq:q.Prime) (hq2:q ≠ 2)
    (h3:3 ∣ q+1)
    (honly3:∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hlt:q < 299) :
    q ∈ ({5,11,17,23,47,53,71,107,191}:Finset ℕ):=by
  obtain ⟨a,b,hab⟩:=two_three_factorization (by omega:0 < q+1) honly3
  have ha1:1 ≤ a:=by
    have h2d:2 ∣ q+1:=by
      have:=Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
      omega
    by_contra h0
    have ha0:a=0:=by omega
    rw [ha0,pow_zero,one_mul] at hab
    rw [hab] at h2d
    exact (by decide:¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2d)
  have hb1:1 ≤ b:=by
    by_contra h0
    have hb0:b=0:=by omega
    rw [hb0,pow_zero,mul_one] at hab
    rw [hab] at h3
    exact (by decide:¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)
  have ha7:a < 7:=by
    by_contra h
    have hge:7 ≤ a:=by omega
    have h1:=Nat.pow_le_pow_right (by norm_num:1 ≤ 2) hge
    have h2:3 ≤ 3^b:=by
      calc 3=3^1:=by norm_num
        _ ≤ 3^b:=Nat.pow_le_pow_right (by norm_num) hb1
    have hprod:=Nat.mul_le_mul h1 h2
    norm_num at hprod
    omega
  have hb5:b < 5:=by
    by_contra h
    have hge:5 ≤ b:=by omega
    have h1:=Nat.pow_le_pow_right (by norm_num:1 ≤ 3) hge
    have h2:2 ≤ 2^a:=by
      calc 2=2^1:=by norm_num
        _ ≤ 2^a:=Nat.pow_le_pow_right (by norm_num) ha1
    have hprod:=Nat.mul_le_mul h2 h1
    norm_num at hprod
    omega
  have hcheck:∀ a ∈ Finset.range 7,∀ b ∈ Finset.range 5,
      1 ≤ a → 1 ≤ b → 2^a*3^b < 300 →
      2^a*3^b - 1 ∈ ({5,11,17,23,47,53,71,107,191}:Finset ℕ) ∨
      ∃ d ∈ ([5,7,11]:List ℕ),
        d < 2^a*3^b - 1 ∧ (2^a*3^b - 1) % d=0:=by
    decide
  have hqeq:q=2^a*3^b - 1:=by omega
  rcases hcheck a (Finset.mem_range.mpr ha7) b (Finset.mem_range.mpr hb5)
      ha1 hb1 (by omega) with hm | ⟨d,hdmem,hdlt,hdmod⟩
  · rwa [← hqeq] at hm
  · exfalso
    rw [← hqeq] at hdlt hdmod
    have hd1:1 < d:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hdmem
      rcases hdmem with rfl | rfl | rfl <;> norm_num
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod)
      with h1 | h2 <;> omega
theorem three_valuation_108:(107+1).factorization 3=3:=by
  have h108:107+1=2^2*3^3:=by norm_num
  rw [h108,Nat.factorization_mul (by norm_num) (by norm_num),Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three]
  simp
theorem three_root_default_124_le_one {q:ℕ} (hq:q.Prime)
    (hq2:q ≠ 2) (hq17:q ≠ 17) (h3:3 ∣ q+1)
    (honly3:∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hnot:q ∉ ({5,11,23,47,53,71}:Finset ℕ)) :
    dp (124/125:ℚ) q ≤ 1:=by
  have hv1:1 ≤ (q+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3)
  by_cases htail:187 ≤ q
  · exact default_le_one_of_lower_bound (by norm_num) (by norm_num)
      (L:=187) (by norm_num) htail hv1 (by norm_num)
  · have hm:=three_root_small_classification hq hq2 h3 honly3 (by omega)
    have h107:q=107:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm hnot
      omega
    subst q
    unfold dp
    rw [three_valuation_108]
    norm_num
theorem three_root_default_199_le_one {q:ℕ} (hq:q.Prime)
    (hq2:q ≠ 2) (hq17:q ≠ 17) (h3:3 ∣ q+1)
    (honly3:∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ q+1 → c=3)
    (hnot:q ∉ ({5,11,23,47,53,71,191}:Finset ℕ)) :
    dp (199/200:ℚ) q ≤ 1:=by
  have hv1:1 ≤ (q+1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3)
  by_cases htail:299 ≤ q
  · exact default_le_one_of_lower_bound (by norm_num) (by norm_num)
      (L:=299) (by norm_num) htail hv1 (by norm_num)
  · have hm:=three_root_small_classification hq hq2 h3 honly3 (by omega)
    have h107:q=107:=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm hnot
      omega
    subst q
    unfold dp
    rw [three_valuation_108]
    norm_num
end E11Forest
namespace E11Forest
open Finset
theorem mandatory_three_roots_subset {R L G:Finset ℕ}
    (hcomplete:∀ p ∈ R,
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) → p ∈ L)
    (hGR:G ⊆ R) (hG3:∀ p ∈ G,3 ∣ p+1)
    (hGleaf:∀ p ∈ G,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) :
    G ⊆ L.filter (fun p => 3 ∣ p+1):=by
  intro p hp
  exact mem_filter.mpr ⟨hcomplete p (hGR hp) (hGleaf p hp),hG3 p hp⟩
theorem three_root_le_one_of_finite_exceptions
    {rho:ℚ} {beta:ℕ → ℚ} {R G F3 E forbidden:Finset ℕ}
    (hupper:∀ p ∈ R,beta p ≤ dp rho p)
    (hforbidden:Disjoint R forbidden)
    (hfinite:∀ p ∈ E,p ∉ G → p ∉ F3 → p ∉ forbidden → beta p ≤ 1)
    (hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ E → dp rho p ≤ 1)
    {p:ℕ} (hp:p ∈ R) (hp3:3 ∣ p+1)
    (hleaf:∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3)
    (hpG:p ∉ G) (hpF:p ∉ F3):beta p ≤ 1:=by
  by_cases hpE:p ∈ E
  · exact hfinite p hpE hpG hpF (fun hpX => disjoint_left.mp hforbidden hp hpX)
  · exact (hupper p hp).trans (hdefault p hp hp3 hleaf hpE)
theorem certificate_contradiction {b:ℕ} {R:Finset ℕ}
    (hR:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (h7:7 ∉ R)
    (hdiv:(∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p))
    (hlower:1601*(∏ p ∈ R,p) ≤ 1000*(∏ p ∈ R,(p+1)))
    (rho:ℚ) (hrho:0 < rho) (hrho1:rho ≤ 1) (beta:ℕ → ℚ)
    (hmajor:∀ p ∈ R,wf rho p ≤ beta p)
    (hupper:∀ p ∈ R,beta p ≤ dp rho p)
    (hstep:∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c)
    (G F3:Finset ℕ) (hGR:G ⊆ R)
    (hG3:∀ p ∈ G,3 ∣ p+1)
    (hGleaf:∀ p ∈ G,∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3)
    (hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ G → p ∉ F3 → beta p ≤ 1)
    (hF1:∀ p ∈ F3 \ G,1 ≤ beta p)
    (h31:1 ≤ beta 31) (h127:1 ≤ beta 127) (h8191:1 ≤ beta 8191)
    (hcap:(∏ p ∈ G,beta p)*(∏ p ∈ F3 \ G,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7):False:=by
  obtain ⟨L,hLR,hleaf,hcomplete,hforest⟩ :=
    forest_upper_of_divisibility hR hdiv rho hrho hrho1 beta hmajor hstep
  have hG:=mandatory_three_roots_subset hcomplete hGR hG3 hGleaf
  have hroot:=root_product_bound beta L G F3
    (fun p hp => (hR p (hLR hp)).1)
    (fun p hp => (hR p (hLR hp)).2.2)
    (fun p hp hpeq => h7 (hpeq ▸ hLR hp))
    hleaf
    (fun p hp => ⟨lt_of_lt_of_le (weighted_factor_pos hrho p) (hmajor p (hLR hp)),
      (hupper p (hLR hp)).trans (default_le_B hrho hrho1 (hR p (hLR hp)).1.two_le)⟩)
    hG (fun p hp hp3 hpG hpF => hthree p (hLR hp) hp3 (hleaf p hp) hpG hpF)
    hF1 h31 h127 h8191
  have hlowerq:(1601/1000:ℚ) ≤ ∏ p ∈ R,(1+1/(p:ℚ)) :=
    nat_ratio_le_abundance (fun p hp => (hR p hp).1.pos) (by decide) hlower
  have hthreshold:(1601/1000:ℚ)*rho^7 ≤ ∏ p ∈ L,beta p :=
    (mul_le_mul_of_nonneg_right hlowerq (pow_nonneg hrho.le 7)).trans hforest
  exact (not_lt_of_ge hthreshold) (hroot.trans_lt hcap)
end E11Forest
namespace E11Forest
def NumericalCase (forbid core noSupplier:List ℕ):Prop :=
  ∀ (b:ℕ) (R:Finset ℕ),
    (∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p) →
    1601*(∏ p ∈ R,p) ≤ 1000*(∏ p ∈ R,(p+1)) →
    (∀ p ∈ forbid,p ∉ R) →
    core.toFinset ⊆ R →
    (∀ p ∈ R,∀ q ∈ noSupplier,¬q ∣ p+1) → False
end E11Forest
namespace E11Forest
def linearEdgeWitnesses (c:ℕ) (allowed forbid core noSupplier:List ℕ)
    (tokens offset:ℕ):List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws =>
      vertexWitnessValid c (2*(offset+1)*c - 1)
        allowed forbid core noSupplier tokens w &&
      linearEdgeWitnesses c allowed forbid core noSupplier tokens (offset+1) ws
theorem linearEdgeWitnesses_getD (c:ℕ) (allowed forbid core noSupplier:List ℕ)
    (tokens:ℕ) (ws:List (ℕ × ℕ × ℕ)) :
    ∀ offset,linearEdgeWitnesses c allowed forbid core noSupplier tokens offset ws=true →
      ∀ i,i < ws.length →
        vertexWitnessValid c (2*(offset+i+1)*c - 1)
          allowed forbid core noSupplier tokens (ws.getD i (0,0,0))=true:=by
  induction ws with
  | nil =>
    intro offset h i hi
    simp at hi
  | cons w ws ih =>
    intro offset h i hi
    simp only [linearEdgeWitnesses,Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [Nat.add_zero,List.getD_cons_zero] using h.1
    | succ i =>
      have hi':i < ws.length:=by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
      have hv:=ih (offset+1) h.2 i hi'
      simpa only [List.getD_cons_succ,Nat.succ_eq_add_one,Nat.add_assoc,
        Nat.add_left_comm,Nat.add_comm] using hv
theorem allEdgeWitnesses_of_linear (c:ℕ) (allowed forbid core noSupplier:List ℕ)
    (tokens:ℕ) (ws:List (ℕ × ℕ × ℕ))
    (h:linearEdgeWitnesses c allowed forbid core noSupplier tokens 0 ws=true) :
    allEdgeWitnesses c allowed forbid core noSupplier tokens ws=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  simpa only [Nat.zero_add] using
    linearEdgeWitnesses_getD c allowed forbid core noSupplier tokens ws 0 h i
      (List.mem_range.mp hi)
end E11Forest
namespace E11Forest
theorem hv_5:(5+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=2) (by norm_num) (by norm_num)
theorem hv_11:(11+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=4) (by norm_num) (by norm_num)
theorem hv_23:(23+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=8) (by norm_num) (by norm_num)
theorem hv_29:(29+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=10) (by norm_num) (by norm_num)
theorem hv_31:(31+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=32) (by norm_num) (by norm_num)
theorem hv_43:(43+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=44) (by norm_num) (by norm_num)
theorem hv_47:(47+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=16) (by norm_num) (by norm_num)
theorem hv_53:(53+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=2) (by norm_num) (by norm_num)
theorem hv_59:(59+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=20) (by norm_num) (by norm_num)
theorem hv_61:(61+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=62) (by norm_num) (by norm_num)
theorem hv_71:(71+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=8) (by norm_num) (by norm_num)
theorem hv_79:(79+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=80) (by norm_num) (by norm_num)
theorem hv_89:(89+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=10) (by norm_num) (by norm_num)
theorem hv_109:(109+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=110) (by norm_num) (by norm_num)
theorem hv_127:(127+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=128) (by norm_num) (by norm_num)
theorem hv_131:(131+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=44) (by norm_num) (by norm_num)
theorem hv_137:(137+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=46) (by norm_num) (by norm_num)
theorem hv_157:(157+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=158) (by norm_num) (by norm_num)
theorem hv_173:(173+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=58) (by norm_num) (by norm_num)
theorem hv_179:(179+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=20) (by norm_num) (by norm_num)
theorem hv_191:(191+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=64) (by norm_num) (by norm_num)
theorem hv_197:(197+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=22) (by norm_num) (by norm_num)
theorem hv_211:(211+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=212) (by norm_num) (by norm_num)
theorem hv_257:(257+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=86) (by norm_num) (by norm_num)
theorem hv_263:(263+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=88) (by norm_num) (by norm_num)
theorem hv_281:(281+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=94) (by norm_num) (by norm_num)
theorem hv_283:(283+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=284) (by norm_num) (by norm_num)
theorem hv_313:(313+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=314) (by norm_num) (by norm_num)
theorem hv_347:(347+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=116) (by norm_num) (by norm_num)
theorem hv_353:(353+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=118) (by norm_num) (by norm_num)
theorem hv_367:(367+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=368) (by norm_num) (by norm_num)
theorem hv_421:(421+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=422) (by norm_num) (by norm_num)
theorem hv_463:(463+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=464) (by norm_num) (by norm_num)
theorem hv_487:(487+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=488) (by norm_num) (by norm_num)
theorem hv_521:(521+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=58) (by norm_num) (by norm_num)
theorem hv_547:(547+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=548) (by norm_num) (by norm_num)
theorem hv_557:(557+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=62) (by norm_num) (by norm_num)
theorem hv_563:(563+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=188) (by norm_num) (by norm_num)
theorem hv_653:(653+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=218) (by norm_num) (by norm_num)
theorem hv_691:(691+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=692) (by norm_num) (by norm_num)
theorem hv_733:(733+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=734) (by norm_num) (by norm_num)
theorem hv_743:(743+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=248) (by norm_num) (by norm_num)
theorem hv_751:(751+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=752) (by norm_num) (by norm_num)
theorem hv_761:(761+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=254) (by norm_num) (by norm_num)
theorem hv_773:(773+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=86) (by norm_num) (by norm_num)
theorem hv_1031:(1031+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=344) (by norm_num) (by norm_num)
theorem hv_1061:(1061+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=118) (by norm_num) (by norm_num)
theorem hv_1093:(1093+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=1094) (by norm_num) (by norm_num)
theorem hv_1307:(1307+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=436) (by norm_num) (by norm_num)
theorem hv_1381:(1381+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=1382) (by norm_num) (by norm_num)
theorem hv_1471:(1471+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=1472) (by norm_num) (by norm_num)
theorem hv_1523:(1523+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=508) (by norm_num) (by norm_num)
theorem hv_1697:(1697+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=566) (by norm_num) (by norm_num)
theorem hv_1877:(1877+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=626) (by norm_num) (by norm_num)
theorem hv_2063:(2063+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=688) (by norm_num) (by norm_num)
theorem hv_2161:(2161+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=2162) (by norm_num) (by norm_num)
theorem hv_2503:(2503+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=2504) (by norm_num) (by norm_num)
theorem hv_2777:(2777+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=926) (by norm_num) (by norm_num)
theorem hv_3083:(3083+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1028) (by norm_num) (by norm_num)
theorem hv_3923:(3923+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=436) (by norm_num) (by norm_num)
theorem hv_4127:(4127+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1376) (by norm_num) (by norm_num)
theorem hv_4397:(4397+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1466) (by norm_num) (by norm_num)
theorem hv_4583:(4583+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1528) (by norm_num) (by norm_num)
theorem hv_4643:(4643+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=172) (by norm_num) (by norm_num)
theorem hv_5051:(5051+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1684) (by norm_num) (by norm_num)
theorem hv_5231:(5231+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1744) (by norm_num) (by norm_num)
theorem hv_5503:(5503+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=5504) (by norm_num) (by norm_num)
theorem hv_5843:(5843+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=1948) (by norm_num) (by norm_num)
theorem hv_6007:(6007+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=6008) (by norm_num) (by norm_num)
theorem hv_6791:(6791+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=2264) (by norm_num) (by norm_num)
theorem hv_6793:(6793+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=6794) (by norm_num) (by norm_num)
theorem hv_6857:(6857+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=254) (by norm_num) (by norm_num)
theorem hv_7577:(7577+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=842) (by norm_num) (by norm_num)
theorem hv_8191:(8191+1).factorization 3=0:=by
  exact v3_eq_of_mul (u:=8192) (by norm_num) (by norm_num)
theorem hv_9011:(9011+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=3004) (by norm_num) (by norm_num)
theorem hv_10103:(10103+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=3368) (by norm_num) (by norm_num)
theorem hv_10463:(10463+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=3488) (by norm_num) (by norm_num)
theorem hv_13751:(13751+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=1528) (by norm_num) (by norm_num)
theorem hv_15017:(15017+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=5006) (by norm_num) (by norm_num)
theorem hv_17657:(17657+1).factorization 3=4:=by
  exact v3_eq_of_mul (u:=218) (by norm_num) (by norm_num)
theorem hv_18287:(18287+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=2032) (by norm_num) (by norm_num)
theorem hv_26387:(26387+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=2932) (by norm_num) (by norm_num)
theorem hv_27431:(27431+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=1016) (by norm_num) (by norm_num)
theorem hv_31391:(31391+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=3488) (by norm_num) (by norm_num)
theorem hv_36671:(36671+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=12224) (by norm_num) (by norm_num)
theorem hv_39581:(39581+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=1466) (by norm_num) (by norm_num)
theorem hv_40751:(40751+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=4528) (by norm_num) (by norm_num)
theorem hv_47087:(47087+1).factorization 3=3:=by
  exact v3_eq_of_mul (u:=1744) (by norm_num) (by norm_num)
theorem hv_48767:(48767+1).factorization 3=1:=by
  exact v3_eq_of_mul (u:=16256) (by norm_num) (by norm_num)
theorem hv_52973:(52973+1).factorization 3=5:=by
  exact v3_eq_of_mul (u:=218) (by norm_num) (by norm_num)
theorem hv_91691:(91691+1).factorization 3=4:=by
  exact v3_eq_of_mul (u:=1132) (by norm_num) (by norm_num)
theorem hv_99053:(99053+1).factorization 3=2:=by
  exact v3_eq_of_mul (u:=11006) (by norm_num) (by norm_num)
end E11Forest
namespace E11Forest.Case_no5
open Finset
def seedForbid:List ℕ:=[2,3,5,7,17,67,83,331,661]
def core:List ℕ:=[]
def noSupplier:List ℕ:=[]
def spent:ℕ:=0
def tokens:ℕ:=7
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(3,5,0)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then 1 else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    exact False.elim (ctx.absent 5 hp (by decide))
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    exact False.elim (ctx.absent 5 hc (by decide))
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_no5
namespace E11Forest.Case_no5
open Finset
def mandatoryRoots:Finset ℕ:=∅
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp [mandatoryRoots] at hp
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_5]
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_no5
namespace E11Forest.Case_no_donor
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,661]
def core:List ℕ:=[5]
def noSupplier:List ℕ:=[5]
def spent:ℕ:=1
def tokens:ℕ:=6
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(8,5,0)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (744/625:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(744/625:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    exact False.elim (ctx.noSupplied p hp 5 (by decide) hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_no_donor
namespace E11Forest.Case_no_donor
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_no_donor
namespace E11Forest.Case_donor_ge127
open Finset
def seedForbid:List ℕ:=[2,3,7,17,19,29,59,67,79,83,89,109,331,661]
def core:List ℕ:=[5]
def noSupplier:List ℕ:=[]
def spent:ℕ:=1
def tokens:ℕ:=6
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (120084211/100000000:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(120084211/100000000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_179:beta 179=(369024/371875:ℚ):=by
  change dp rho 179=(369024/371875:ℚ)
  unfold dp rho
  rw [hv_179]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_5:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(2,19,0),(2,29,0),(1,3,0),(1,7,0),(2,59,0),(1,3,0),(2,79,0),
  (2,89,0),(1,3,0),(2,109,0),(1,7,0),(1,3,0),(3,7,0),(5,5,0),(1,3,0),
  (1,13,0),(0,179,0),(1,3,0),(5,5,0),(1,11,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_5_length:edge_5.length=22:=by rfl
set_option maxRecDepth 4096 in
theorem edge_5_checked :
    allEdgeWitnesses 5 [179] forbid core noSupplier tokens edge_5=true:=by
  apply allEdgeWitnesses_of_linear 5 [179] forbid core noSupplier tokens edge_5
  decide
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_5_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_5,bv_179,bv_5]
      norm_num
    · have hcut:229 ≤ p:=by
        rw [edge_5_length] at ht
        omega
      apply potential_step_from_cut (cut:=229) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_5,bv_5]
      norm_num
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_donor_ge127
namespace E11Forest.Case_donor_ge127
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor_ge127
namespace E11Forest.Case_donor_59
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,661]
def core:List ℕ:=[5,59]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,59)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (1876841277/1562500000:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=59 then (20181089/20000000:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1876841277/1562500000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_59:beta 59=(20181089/20000000:ℚ):=by
  norm_num [beta]
theorem wv_59:wf rho 59=(1488/1475:ℚ):=by
  unfold wf rho
  rw [hv_59]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_353:beta 353=(29264/29375:ℚ):=by
  change dp rho 353=(29264/29375:ℚ)
  unfold dp rho
  rw [hv_353]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1061:beta 1061=(10886208/11046875:ℚ):=by
  change dp rho 1061=(10886208/11046875:ℚ)
  unfold dp rho
  rw [hv_1061]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_59:p=59
  · subst p
    rw [wv_59,bv_59]
    unfold dp rho
    rw [hv_59]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_59,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_59:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,353,0),(1,3,0),(1,19,0),(1,7,0),(1,3,0),(1,23,0),
  (0,1061,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),(1,13,0),(1,29,0),(1,3,0),
  (1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),(4,23,0),(1,19,0),
  (1,3,0),(4,13,0),(1,5,0),(1,3,0),(1,11,0),(4,5,0),(1,3,0),(1,5,0),
  (1,17,0),(1,3,0),(4,5,0),(1,31,0),(1,3,0),(4,19,0),(1,43,0),(1,3,0),
  (1,7,0),(1,5,0),(1,3,0),(1,29,0),(4,5,0),(1,3,0),(1,5,0),(1,7,0),
  (1,3,0),(1,17,0),(1,11,0),(1,3,0),(1,13,0),(1,23,0),(1,3,0),(4,7,0),
  (1,5,0),(1,3,0),(5,59,0),(4,5,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(1,71,0),(1,7,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_59_length:edge_59.length=70:=by rfl
set_option maxRecDepth 4096 in
theorem edge_59_checked :
    allEdgeWitnesses 59 [353,1061] forbid core noSupplier tokens edge_59=true:=by
  apply allEdgeWitnesses_of_linear 59 [353,1061] forbid core noSupplier tokens edge_59
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=59
    · subst p
      rw [wv_5,bv_59,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 59 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_59:c=59
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_59_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_59,bv_353,bv_59]
        norm_num
      · rw [wv_59,bv_1061,bv_59]
        norm_num
    · have hcut:8377 ≤ p:=by
        rw [edge_59_length] at ht
        omega
      apply potential_step_from_cut (cut:=8377) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_59,bv_59]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_59,if_neg h_61,if_neg h_127]
end E11Forest.Case_donor_59
namespace E11Forest.Case_donor_59
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor_59
namespace E11Forest.Case_donor_79
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,661]
def core:List ℕ:=[5,79]
def noSupplier:List ℕ:=[]
def spent:ℕ:=1
def tokens:ℕ:=6
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(19,(6,5,79)),(37,(3,19,0)),(73,(3,37,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (4756368099/3906250000:ℚ) else
  if p=11 then (110757223/100000000:ℚ) else
  if p=23 then (103938779/100000000:ℚ) else
  if p=31 then (52573483/50000000:ℚ) else
  if p=43 then (6396639/6250000:ℚ) else
  if p=47 then (50732229/50000000:ℚ) else
  if p=53 then (6260843/6250000:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=71 then (12518379/12500000:ℚ) else
  if p=79 then (51143743/50000000:ℚ) else
  if p=127 then (100792457/100000000:ℚ) else
  if p=157 then (25252223/25000000:ℚ) else
  if p=211 then (100716329/100000000:ℚ) else
  if p=283 then (25088841/25000000:ℚ) else
  if p=313 then (20073919/20000000:ℚ) else
  if p=367 then (50205643/50000000:ℚ) else
  if p=421 then (100241251/100000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  if p=733 then (100138429/100000000:ℚ) else
  if p=751 then (100151829/100000000:ℚ) else
  if p=2503 then (50024973/50000000:ℚ) else
  if p=5503 then (100020173/100000000:ℚ) else
  if p=6007 then (12502331/12500000:ℚ) else
  if p=6793 then (50008361/50000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(4756368099/3906250000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(110757223/100000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(103938779/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(52573483/50000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(6396639/6250000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(50732229/50000000:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(6260843/6250000:ℚ):=by
  norm_num [beta]
theorem wv_53:wf rho 53=(102957696/103515625:ℚ):=by
  unfold wf rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(12518379/12500000:ℚ):=by
  norm_num [beta]
theorem wv_71:wf rho 71=(1107072/1109375:ℚ):=by
  unfold wf rho
  rw [hv_71]
  norm_num
theorem bv_79:beta 79=(51143743/50000000:ℚ):=by
  norm_num [beta]
theorem wv_79:wf rho 79=(80/79:ℚ):=by
  unfold wf rho
  rw [hv_79]
  norm_num
theorem bv_127:beta 127=(100792457/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_157:beta 157=(25252223/25000000:ℚ):=by
  norm_num [beta]
theorem wv_157:wf rho 157=(158/157:ℚ):=by
  unfold wf rho
  rw [hv_157]
  norm_num
theorem bv_211:beta 211=(100716329/100000000:ℚ):=by
  norm_num [beta]
theorem wv_211:wf rho 211=(212/211:ℚ):=by
  unfold wf rho
  rw [hv_211]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_283:beta 283=(25088841/25000000:ℚ):=by
  norm_num [beta]
theorem wv_283:wf rho 283=(284/283:ℚ):=by
  unfold wf rho
  rw [hv_283]
  norm_num
theorem bv_313:beta 313=(20073919/20000000:ℚ):=by
  norm_num [beta]
theorem wv_313:wf rho 313=(314/313:ℚ):=by
  unfold wf rho
  rw [hv_313]
  norm_num
theorem bv_367:beta 367=(50205643/50000000:ℚ):=by
  norm_num [beta]
theorem wv_367:wf rho 367=(368/367:ℚ):=by
  unfold wf rho
  rw [hv_367]
  norm_num
theorem bv_421:beta 421=(100241251/100000000:ℚ):=by
  norm_num [beta]
theorem wv_421:wf rho 421=(422/421:ℚ):=by
  unfold wf rho
  rw [hv_421]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_733:beta 733=(100138429/100000000:ℚ):=by
  norm_num [beta]
theorem wv_733:wf rho 733=(734/733:ℚ):=by
  unfold wf rho
  rw [hv_733]
  norm_num
theorem bv_751:beta 751=(100151829/100000000:ℚ):=by
  norm_num [beta]
theorem wv_751:wf rho 751=(752/751:ℚ):=by
  unfold wf rho
  rw [hv_751]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_1697:beta 1697=(140368/141375:ℚ):=by
  change dp rho 1697=(140368/141375:ℚ)
  unfold dp rho
  rw [hv_1697]
  norm_num
theorem bv_1877:beta 1877=(155248/156375:ℚ):=by
  change dp rho 1877=(155248/156375:ℚ)
  unfold dp rho
  rw [hv_1877]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_2503:beta 2503=(50024973/50000000:ℚ):=by
  norm_num [beta]
theorem wv_2503:wf rho 2503=(2504/2503:ℚ):=by
  unfold wf rho
  rw [hv_2503]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4397:beta 4397=(363568/366375:ℚ):=by
  change dp rho 4397=(363568/366375:ℚ)
  unfold dp rho
  rw [hv_4397]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_5051:beta 5051=(417632/420875:ℚ):=by
  change dp rho 5051=(417632/420875:ℚ)
  unfold dp rho
  rw [hv_5051]
  norm_num
theorem bv_5503:beta 5503=(100020173/100000000:ℚ):=by
  norm_num [beta]
theorem wv_5503:wf rho 5503=(5504/5503:ℚ):=by
  unfold wf rho
  rw [hv_5503]
  norm_num
theorem bv_5843:beta 5843=(483104/486875:ℚ):=by
  change dp rho 5843=(483104/486875:ℚ)
  unfold dp rho
  rw [hv_5843]
  norm_num
theorem bv_6007:beta 6007=(12502331/12500000:ℚ):=by
  norm_num [beta]
theorem wv_6007:wf rho 6007=(6008/6007:ℚ):=by
  unfold wf rho
  rw [hv_6007]
  norm_num
theorem bv_6791:beta 6791=(561472/565875:ℚ):=by
  change dp rho 6791=(561472/565875:ℚ)
  unfold dp rho
  rw [hv_6791]
  norm_num
theorem bv_6793:beta 6793=(50008361/50000000:ℚ):=by
  norm_num [beta]
theorem wv_6793:wf rho 6793=(6794/6793:ℚ):=by
  unfold wf rho
  rw [hv_6793]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_7577:beta 7577=(77679552/78921875:ℚ):=by
  change dp rho 7577=(77679552/78921875:ℚ)
  unfold dp rho
  rw [hv_7577]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_9011:beta 9011=(744992/750875:ℚ):=by
  change dp rho 9011=(744992/750875:ℚ)
  unfold dp rho
  rw [hv_9011]
  norm_num
theorem bv_10103:beta 10103=(835264/841875:ℚ):=by
  change dp rho 10103=(835264/841875:ℚ)
  unfold dp rho
  rw [hv_10103]
  norm_num
theorem bv_15017:beta 15017=(1241488/1251375:ℚ):=by
  change dp rho 15017=(1241488/1251375:ℚ)
  unfold dp rho
  rw [hv_15017]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_26387:beta 26387=(270494592/274859375:ℚ):=by
  change dp rho 26387=(270494592/274859375:ℚ)
  unfold dp rho
  rw [hv_26387]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_39581:beta 39581=(50311994112/51537109375:ℚ):=by
  change dp rho 39581=(50311994112/51537109375:ℚ)
  unfold dp rho
  rw [hv_39581]
  norm_num
theorem bv_40751:beta 40751=(417735168/424484375:ℚ):=by
  change dp rho 40751=(417735168/424484375:ℚ)
  unfold dp rho
  rw [hv_40751]
  norm_num
theorem bv_91691:beta 91691=(14451965872128/14923583984375:ℚ):=by
  change dp rho 91691=(14451965872128/14923583984375:ℚ)
  unfold dp rho
  rw [hv_91691]
  norm_num
theorem bv_99053:beta 99053=(1015369536/1031796875:ℚ):=by
  change dp rho 99053=(1015369536/1031796875:ℚ)
  unfold dp rho
  rw [hv_99053]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_53:p=53
  · subst p
    rw [wv_53,bv_53]
    unfold dp rho
    rw [hv_53]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_71:p=71
  · subst p
    rw [wv_71,bv_71]
    unfold dp rho
    rw [hv_71]
    norm_num
  by_cases h_79:p=79
  · subst p
    rw [wv_79,bv_79]
    unfold dp rho
    rw [hv_79]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  by_cases h_157:p=157
  · subst p
    rw [wv_157,bv_157]
    unfold dp rho
    rw [hv_157]
    norm_num
  by_cases h_211:p=211
  · subst p
    rw [wv_211,bv_211]
    unfold dp rho
    rw [hv_211]
    norm_num
  by_cases h_283:p=283
  · subst p
    rw [wv_283,bv_283]
    unfold dp rho
    rw [hv_283]
    norm_num
  by_cases h_313:p=313
  · subst p
    rw [wv_313,bv_313]
    unfold dp rho
    rw [hv_313]
    norm_num
  by_cases h_367:p=367
  · subst p
    rw [wv_367,bv_367]
    unfold dp rho
    rw [hv_367]
    norm_num
  by_cases h_421:p=421
  · subst p
    rw [wv_421,bv_421]
    unfold dp rho
    rw [hv_421]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  by_cases h_733:p=733
  · subst p
    rw [wv_733,bv_733]
    unfold dp rho
    rw [hv_733]
    norm_num
  by_cases h_751:p=751
  · subst p
    rw [wv_751,bv_751]
    unfold dp rho
    rw [hv_751]
    norm_num
  by_cases h_2503:p=2503
  · subst p
    rw [wv_2503,bv_2503]
    unfold dp rho
    rw [hv_2503]
    norm_num
  by_cases h_5503:p=5503
  · subst p
    rw [wv_5503,bv_5503]
    unfold dp rho
    rw [hv_5503]
    norm_num
  by_cases h_6007:p=6007
  · subst p
    rw [wv_6007,bv_6007]
    unfold dp rho
    rw [hv_6007]
    norm_num
  by_cases h_6793:p=6793
  · subst p
    rw [wv_6793,bv_6793]
    unfold dp rho
    rw [hv_6793]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_53,if_neg h_61,if_neg h_71,if_neg h_79,if_neg h_127,if_neg h_157,if_neg h_211,if_neg h_283,if_neg h_313,if_neg h_367,if_neg h_421,if_neg h_487,if_neg h_733,if_neg h_751,if_neg h_2503,if_neg h_5503,if_neg h_6007,if_neg h_6793]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(0,367,0),
  (1,7,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=10:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137,367] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137,367] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(0,5503,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,13,0),(1,3,0),(1,41,0),
  (3,73,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,19,0),(0,6793,0),(1,3,0),
  (1,5,0),(1,11,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),(4,29,0),(1,7,0),
  (1,3,0),(1,71,0),(1,5,0),(1,3,0),(1,11,0),(1,59,0),(1,3,0),(1,5,0),
  (1,19,0),(1,3,0),(4,11,0),(4,5,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (4,5,0),(1,5,0),(1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(4,19,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=115:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643,5503,6793] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643,5503,6793] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0),(0,751,0),
  (1,5,0),(1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=14:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563,751] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563,751] forbid core noSupplier tokens edge_47
  decide
def edge_53:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,211,0)
]
set_option maxRecDepth 4096 in
theorem edge_53_length:edge_53.length=2:=by rfl
set_option maxRecDepth 4096 in
theorem edge_53_checked :
    allEdgeWitnesses 53 [211] forbid core noSupplier tokens edge_53=true:=by
  apply allEdgeWitnesses_of_linear 53 [211] forbid core noSupplier tokens edge_53
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_71:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,283,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_71_length:edge_71.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [283] forbid core noSupplier tokens edge_71=true:=by
  apply allEdgeWitnesses_of_linear 71 [283] forbid core noSupplier tokens edge_71
  decide
def edge_79:List (ℕ × ℕ × ℕ):=[
  (0,157,0)
]
set_option maxRecDepth 4096 in
theorem edge_79_length:edge_79.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_79_checked :
    allEdgeWitnesses 79 [157] forbid core noSupplier tokens edge_79=true:=by
  apply allEdgeWitnesses_of_linear 79 [157] forbid core noSupplier tokens edge_79
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=156:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431] forbid core noSupplier tokens edge_127
  decide
def edge_157:List (ℕ × ℕ × ℕ):=[
  (0,313,0)
]
set_option maxRecDepth 4096 in
theorem edge_157_length:edge_157.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_157_checked :
    allEdgeWitnesses 157 [313] forbid core noSupplier tokens edge_157=true:=by
  apply allEdgeWitnesses_of_linear 157 [313] forbid core noSupplier tokens edge_157
  decide
def edge_211:List (ℕ × ℕ × ℕ):=[
  (0,421,0)
]
set_option maxRecDepth 4096 in
theorem edge_211_length:edge_211.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_211_checked :
    allEdgeWitnesses 211 [421] forbid core noSupplier tokens edge_211=true:=by
  apply allEdgeWitnesses_of_linear 211 [421] forbid core noSupplier tokens edge_211
  decide
def edge_283:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,1697,0),(1,31,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),
  (1,11,0),(4,5,0),(1,3,0),(0,6791,0),(1,7,0),(1,3,0),(1,13,0),(1,5,0),
  (1,3,0),(1,61,0),(4,19,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,17,0),
  (4,5,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (1,19,0),(1,7,0),(1,3,0),(1,5,0),(1,43,0),(1,3,0),(4,13,0),(4,5,0),
  (1,3,0),(1,11,0),(4,43,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,7,0),
  (4,7,0),(1,3,0),(1,5,0),(1,19,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),
  (4,19,0),(1,17,0),(1,3,0),(1,29,0),(1,5,0),(1,3,0),(1,181,0),(1,11,0),
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(0,40751,0),
  (1,79,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,131,0),(1,61,0),(1,3,0),
  (1,5,0),(4,41,0),(1,3,0),(4,7,0),(4,5,0),(1,3,0),(1,41,0),(4,11,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,13,0),(1,83,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(1,137,0),(4,5,0),(1,3,0),(4,17,0),(1,97,0),(1,3,0),
  (1,67,0),(1,5,0),(1,3,0),(1,11,0),(1,17,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(1,113,0),(4,5,0),(1,3,0),(4,13,0),(1,7,0),(1,3,0),(1,23,0),
  (1,5,0),(1,3,0),(1,43,0),(4,31,0),(1,3,0),(1,5,0),(4,127,0),(1,3,0),
  (4,43,0),(1,11,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),(1,109,0),(1,5,0),
  (1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,149,0),
  (1,13,0),(1,3,0),(1,19,0),(1,211,0),(1,3,0),(1,73,0),(1,5,0),(1,3,0),
  (1,7,0),(1,101,0),(1,3,0),(1,5,0),(4,157,0),(1,3,0),(1,31,0),(1,7,0),
  (1,3,0),(0,91691,0),(1,11,0),(1,3,0),(1,47,0),(1,5,0),(1,3,0),(4,7,0),
  (1,41,0),(1,3,0),(1,5,0),(1,67,0),(1,3,0),(1,7,0),(1,37,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_283_length:edge_283.length=176:=by rfl
set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [1697,6791,40751,91691] forbid core noSupplier tokens edge_283=true:=by
  apply allEdgeWitnesses_of_linear 283 [1697,6791,40751,91691] forbid core noSupplier tokens edge_283
  decide
def edge_313:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,1877,0),(0,2503,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_313_length:edge_313.length=6:=by rfl
set_option maxRecDepth 4096 in
theorem edge_313_checked :
    allEdgeWitnesses 313 [1877,2503] forbid core noSupplier tokens edge_313=true:=by
  apply allEdgeWitnesses_of_linear 313 [1877,2503] forbid core noSupplier tokens edge_313
  decide
def edge_367:List (ℕ × ℕ × ℕ):=[
  (0,733,0)
]
set_option maxRecDepth 4096 in
theorem edge_367_length:edge_367.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_367_checked :
    allEdgeWitnesses 367 [733] forbid core noSupplier tokens edge_367=true:=by
  apply allEdgeWitnesses_of_linear 367 [733] forbid core noSupplier tokens edge_367
  decide
def edge_421:List (ℕ × ℕ × ℕ):=[
  (1,29,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(0,5051,0),(1,71,0),(1,3,0),
  (0,7577,0),(4,5,0),(1,3,0),(0,10103,0),(1,5,0),(1,3,0),(1,73,0),(1,19,0),
  (1,3,0),(1,5,0),(1,17,0),(1,3,0),(4,7,0),(4,11,0),(1,3,0),(1,11,0),
  (1,7,0),(1,3,0),(1,127,0),(1,5,0),(1,3,0),(1,13,0),(1,43,0),(1,3,0),
  (1,5,0),(4,17,0),(1,3,0),(1,17,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,5,0),(1,3,0),(4,5,0),(1,7,0),(1,3,0),(1,5,0),
  (4,7,0),(1,3,0),(1,23,0),(4,13,0),(1,3,0),(1,19,0),(4,5,0),(1,3,0),
  (1,11,0),(1,5,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_421_length:edge_421.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_421_checked :
    allEdgeWitnesses 421 [5051,7577,10103] forbid core noSupplier tokens edge_421=true:=by
  apply allEdgeWitnesses_of_linear 421 [5051,7577,10103] forbid core noSupplier tokens edge_421
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(0,5843,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [5843] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [5843] forbid core noSupplier tokens edge_487
  decide
def edge_733:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,4397,0),(1,11,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),
  (1,79,0),(1,107,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),(1,11,0),(1,5,0),
  (1,3,0),(0,26387,0),(1,7,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,151,0),
  (1,67,0),(1,3,0),(0,39581,0),(4,7,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),
  (1,7,0),(4,17,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(4,13,0),(1,7,0),
  (1,3,0),(1,23,0),(1,13,0),(1,3,0),(1,41,0),(1,5,0),(1,3,0),(1,11,0),
  (1,29,0),(1,3,0),(1,5,0),(4,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),
  (4,19,0),(4,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(4,7,0),(1,17,0),
  (1,3,0),(1,5,0),(4,67,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_733_length:edge_733.length=68:=by rfl
set_option maxRecDepth 4096 in
theorem edge_733_checked :
    allEdgeWitnesses 733 [4397,26387,39581] forbid core noSupplier tokens edge_733=true:=by
  apply allEdgeWitnesses_of_linear 733 [4397,26387,39581] forbid core noSupplier tokens edge_733
  decide
def edge_751:List (ℕ × ℕ × ℕ):=[
  (1,19,0),(1,3,0),(1,5,0),(0,6007,0),(1,3,0),(0,9011,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_751_length:edge_751.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [6007,9011] forbid core noSupplier tokens edge_751=true:=by
  apply allEdgeWitnesses_of_linear 751 [6007,9011] forbid core noSupplier tokens edge_751
  decide
def edge_2503:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,15017,0)
]
set_option maxRecDepth 4096 in
theorem edge_2503_length:edge_2503.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_2503_checked :
    allEdgeWitnesses 2503 [15017] forbid core noSupplier tokens edge_2503=true:=by
  apply allEdgeWitnesses_of_linear 2503 [15017] forbid core noSupplier tokens edge_2503
  decide
def edge_5503:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(1,137,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,99053,0)
]
set_option maxRecDepth 4096 in
theorem edge_5503_length:edge_5503.length=9:=by rfl
set_option maxRecDepth 4096 in
theorem edge_5503_checked :
    allEdgeWitnesses 5503 [99053] forbid core noSupplier tokens edge_5503=true:=by
  apply allEdgeWitnesses_of_linear 5503 [99053] forbid core noSupplier tokens edge_5503
  decide
def edge_6007:List (ℕ × ℕ × ℕ):=[
  (1,41,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(1,11,0),(1,13,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_6007_length:edge_6007.length=8:=by rfl
set_option maxRecDepth 4096 in
theorem edge_6007_checked :
    allEdgeWitnesses 6007 [] forbid core noSupplier tokens edge_6007=true:=by
  apply allEdgeWitnesses_of_linear 6007 [] forbid core noSupplier tokens edge_6007
  decide
def edge_6793:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(1,53,0),(1,31,0),(1,3,0),(1,5,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_6793_length:edge_6793.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_6793_checked :
    allEdgeWitnesses 6793 [] forbid core noSupplier tokens edge_6793=true:=by
  apply allEdgeWitnesses_of_linear 6793 [] forbid core noSupplier tokens edge_6793
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=79
    · subst p
      rw [wv_5,bv_79,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 79 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:87 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=87) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_23,bv_137,bv_23]
        norm_num
      · rw [wv_23,bv_367,bv_23]
        norm_num
    · have hcut:488 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=488) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:109 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=109) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
      · rw [wv_43,bv_5503,bv_43]
        norm_num
      · rw [wv_43,bv_6793,bv_43]
        norm_num
    · have hcut:9916 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=9916) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
      · rw [wv_47,bv_751,bv_47]
        norm_num
    · have hcut:1319 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=1319) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_53:c=53
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_53_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_53,bv_211,bv_53]
      norm_num
    · have hcut:281 ≤ p:=by
        rw [edge_53_length] at ht
        omega
      apply potential_step_from_cut (cut:=281) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_53,bv_53]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_71:c=71
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_71_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_71,bv_283,bv_71]
      norm_num
    · have hcut:564 ≤ p:=by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut:=564) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71,bv_71]
      norm_num
  by_cases h_79:c=79
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_79_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_79,bv_157,bv_79]
      norm_num
    · have hcut:200 ≤ p:=by
        rw [edge_79_length] at ht
        omega
      apply potential_step_from_cut (cut:=200) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_79,bv_79]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
    · have hcut:39874 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=39874) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  by_cases h_157:c=157
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_157_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_157,bv_313,bv_157]
      norm_num
    · have hcut:543 ≤ p:=by
        rw [edge_157_length] at ht
        omega
      apply potential_step_from_cut (cut:=543) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_157,bv_157]
      norm_num
  by_cases h_211:c=211
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_211_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_211,bv_421,bv_211]
      norm_num
    · have hcut:831 ≤ p:=by
        rw [edge_211_length] at ht
        omega
      apply potential_step_from_cut (cut:=831) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_211,bv_211]
      norm_num
  by_cases h_283:c=283
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_283,bv_1697,bv_283]
        norm_num
      · rw [wv_283,bv_6791,bv_283]
        norm_num
      · rw [wv_283,bv_40751,bv_283]
        norm_num
      · rw [wv_283,bv_91691,bv_283]
        norm_num
    · have hcut:99999 ≤ p:=by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut:=99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283,bv_283]
      norm_num
  by_cases h_313:c=313
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_313_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_313,bv_1877,bv_313]
        norm_num
      · rw [wv_313,bv_2503,bv_313]
        norm_num
    · have hcut:4006 ≤ p:=by
        rw [edge_313_length] at ht
        omega
      apply potential_step_from_cut (cut:=4006) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_313,bv_313]
      norm_num
  by_cases h_367:c=367
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_367_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_367,bv_733,bv_367]
      norm_num
    · have hcut:1446 ≤ p:=by
        rw [edge_367_length] at ht
        omega
      apply potential_step_from_cut (cut:=1446) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_367,bv_367]
      norm_num
  by_cases h_421:c=421
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_421_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_421,bv_5051,bv_421]
        norm_num
      · rw [wv_421,bv_7577,bv_421]
        norm_num
      · rw [wv_421,bv_10103,bv_421]
        norm_num
    · have hcut:53874 ≤ p:=by
        rw [edge_421_length] at ht
        omega
      apply potential_step_from_cut (cut:=53874) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_421,bv_421]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_487,bv_5843,bv_487]
      norm_num
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  by_cases h_733:c=733
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_733_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_733,bv_4397,bv_733]
        norm_num
      · rw [wv_733,bv_26387,bv_733]
        norm_num
      · rw [wv_733,bv_39581,bv_733]
        norm_num
    · have hcut:99970 ≤ p:=by
        rw [edge_733_length] at ht
        omega
      apply potential_step_from_cut (cut:=99970) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_733,bv_733]
      norm_num
  by_cases h_751:c=751
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_751,bv_6007,bv_751]
        norm_num
      · rw [wv_751,bv_9011,bv_751]
        norm_num
    · have hcut:10726 ≤ p:=by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut:=10726) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751,bv_751]
      norm_num
  by_cases h_2503:c=2503
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_2503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_2503,bv_15017,bv_2503]
      norm_num
    · have hcut:20022 ≤ p:=by
        rw [edge_2503_length] at ht
        omega
      apply potential_step_from_cut (cut:=20022) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_2503,bv_2503]
      norm_num
  by_cases h_5503:c=5503
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_5503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_5503,bv_99053,bv_5503]
      norm_num
    · have hcut:99965 ≤ p:=by
        rw [edge_5503_length] at ht
        omega
      apply potential_step_from_cut (cut:=99965) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_5503,bv_5503]
      norm_num
  by_cases h_6007:c=6007
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_6007_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99980 ≤ p:=by
        rw [edge_6007_length] at ht
        omega
      apply potential_step_from_cut (cut:=99980) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_6007,bv_6007]
      norm_num
  by_cases h_6793:c=6793
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_6793_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99968 ≤ p:=by
        rw [edge_6793_length] at ht
        omega
      apply potential_step_from_cut (cut:=99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_6793,bv_6793]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_53,if_neg h_61,if_neg h_71,if_neg h_79,if_neg h_127,if_neg h_157,if_neg h_211,if_neg h_283,if_neg h_313,if_neg h_367,if_neg h_421,if_neg h_487,if_neg h_733,if_neg h_751,if_neg h_2503,if_neg h_5503,if_neg h_6007,if_neg h_6793]
end E11Forest.Case_donor_79
namespace E11Forest.Case_donor_79
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor_79
namespace E11Forest.Case_donor_89
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,661]
def core:List ℕ:=[5,89]
def noSupplier:List ℕ:=[]
def spent:ℕ:=3
def tokens:ℕ:=4
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,89)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (744/625:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=89 then (99652051/100000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(744/625:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_89:beta 89=(99652051/100000000:ℚ):=by
  norm_num [beta]
theorem wv_89:wf rho 89=(276768/278125:ℚ):=by
  unfold wf rho
  rw [hv_89]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_89:p=89
  · subst p
    rw [wv_89,bv_89]
    unfold dp rho
    rw [hv_89]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_89,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_89:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_89_length:edge_89.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_89_checked :
    allEdgeWitnesses 89 [] forbid core noSupplier tokens edge_89=true:=by
  apply allEdgeWitnesses_of_linear 89 [] forbid core noSupplier tokens edge_89
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=89
    · subst p
      rw [wv_5,bv_89,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 89 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_89:c=89
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_89_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:1423 ≤ p:=by
        rw [edge_89_length] at ht
        omega
      apply potential_step_from_cut (cut:=1423) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_89,bv_89]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_89,if_neg h_127]
end E11Forest.Case_donor_89
namespace E11Forest.Case_donor_89
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor_89
namespace E11Forest.Case_donor_109
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,661]
def core:List ℕ:=[5,11,109]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(19,(6,5,109)),(41,(3,7,0)),(79,(6,5,109)),(97,(3,7,0)),(151,(3,19,0)),(157,(3,79,0)),(163,(3,41,0)),(193,(3,97,0)),(229,(6,5,109))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (1173207183/976562500:ℚ) else
  if p=11 then (1488/1375:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=109 then (12615131/12500000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1173207183/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(1488/1375:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_109:beta 109=(12615131/12500000:ℚ):=by
  norm_num [beta]
theorem wv_109:wf rho 109=(110/109:ℚ):=by
  unfold wf rho
  rw [hv_109]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_653:beta 653=(54064/54375:ℚ):=by
  change dp rho 653=(54064/54375:ℚ)
  unfold dp rho
  rw [hv_653]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_1307:beta 1307=(108128/108875:ℚ):=by
  change dp rho 1307=(108128/108875:ℚ)
  unfold dp rho
  rw [hv_1307]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_3923:beta 3923=(40223616/40859375:ℚ):=by
  change dp rho 3923=(40223616/40859375:ℚ)
  unfold dp rho
  rw [hv_3923]
  norm_num
theorem bv_5231:beta 5231=(432512/435875:ℚ):=by
  change dp rho 5231=(432512/435875:ℚ)
  unfold dp rho
  rw [hv_5231]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_10463:beta 10463=(27904/28125:ℚ):=by
  change dp rho 10463=(27904/28125:ℚ)
  unfold dp rho
  rw [hv_10463]
  norm_num
theorem bv_17657:beta 17657=(2783152438272/2873779296875:ℚ):=by
  change dp rho 17657=(2783152438272/2873779296875:ℚ)
  unfold dp rho
  rw [hv_17657]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_31391:beta 31391=(321788928/326984375:ℚ):=by
  change dp rho 31391=(321788928/326984375:ℚ)
  unfold dp rho
  rw [hv_31391]
  norm_num
theorem bv_47087:beta 47087=(59852740608/61310546875:ℚ):=by
  change dp rho 47087=(59852740608/61310546875:ℚ)
  unfold dp rho
  rw [hv_47087]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bv_52973:beta 52973=(1035332707037184/1077728271484375:ℚ):=by
  change dp rho 52973=(1035332707037184/1077728271484375:ℚ)
  unfold dp rho
  rw [hv_52973]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_109:p=109
  · subst p
    rw [wv_109,bv_109]
    unfold dp rho
    rw [hv_109]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_109,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_109:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(0,653,0),(1,13,0),(1,3,0),(0,1307,0),(1,5,0),(1,3,0),
  (1,37,0),(4,5,0),(1,3,0),(1,5,0),(4,13,0),(1,3,0),(1,7,0),(1,11,0),
  (1,3,0),(0,3923,0),(1,41,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(0,5231,0),
  (4,5,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(1,13,0),(1,29,0),(1,3,0),
  (4,11,0),(4,17,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,13,0),(4,5,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,37,0),(1,3,0),(0,10463,0),
  (1,11,0),(1,3,0),(4,17,0),(1,5,0),(1,3,0),(1,79,0),(1,19,0),(1,3,0),
  (1,5,0),(1,47,0),(1,3,0),(1,11,0),(4,61,0),(1,3,0),(1,31,0),(1,7,0),
  (1,3,0),(4,11,0),(1,5,0),(1,3,0),(1,13,0),(4,5,0),(1,3,0),(1,5,0),
  (4,73,0),(1,3,0),(4,5,0),(4,19,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (0,17657,0),(1,5,0),(1,3,0),(4,7,0),(1,7,0),(1,3,0),(1,5,0),(4,11,0),
  (1,3,0),(1,23,0),(1,83,0),(1,3,0),(1,11,0),(1,31,0),(1,3,0),(1,17,0),
  (1,5,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(1,5,0),(4,103,0),(1,3,0),
  (1,47,0),(1,7,0),(1,3,0),(1,13,0),(5,109,0),(1,3,0),(4,37,0),(1,5,0),
  (1,3,0),(4,19,0),(1,11,0),(1,3,0),(1,5,0),(1,29,0),(1,3,0),(1,7,0),
  (1,13,0),(1,3,0),(4,41,0),(4,31,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,61,0),(1,17,0),(1,3,0),(1,5,0),(1,79,0),(1,3,0),(4,5,0),(1,23,0),
  (1,3,0),(1,67,0),(1,157,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(0,31391,0),
  (1,73,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,19,0),(3,151,0),(1,3,0),
  (4,17,0),(1,59,0),(1,3,0),(1,31,0),(1,5,0),(1,3,0),(1,11,0),(1,13,0),
  (1,3,0),(1,5,0),(3,163,0),(1,3,0),(4,5,0),(4,83,0),(1,3,0),(1,53,0),
  (1,7,0),(1,3,0),(4,19,0),(1,5,0),(1,3,0),(1,83,0),(4,5,0),(1,3,0),
  (1,5,0),(4,89,0),(1,3,0),(4,5,0),(1,11,0),(1,3,0),(1,7,0),(4,23,0),
  (1,3,0),(1,13,0),(1,5,0),(1,3,0),(4,7,0),(1,7,0),(1,3,0),(1,5,0),
  (3,193,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(1,17,0),(1,13,0),(1,3,0),
  (1,43,0),(1,5,0),(1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(4,13,0),
  (1,3,0),(4,5,0),(1,7,0),(1,3,0),(1,59,0),(1,11,0),(1,3,0),(0,47087,0),
  (1,5,0),(1,3,0),(4,73,0),(1,199,0),(1,3,0),(1,5,0),(1,173,0),(1,3,0),
  (1,7,0),(1,19,0),(1,3,0),(1,23,0),(3,229,0),(1,3,0),(1,37,0),(1,5,0),
  (1,3,0),(1,29,0),(4,5,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,113,0),
  (1,107,0),(1,3,0),(0,52973,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),
  (1,17,0),(4,5,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(4,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_109_length:edge_109.length=255:=by rfl
set_option maxRecDepth 4096 in
theorem edge_109_checked :
    allEdgeWitnesses 109 [653,1307,3923,5231,10463,17657,31391,47087,52973] forbid core noSupplier tokens edge_109=true:=by
  apply allEdgeWitnesses_of_linear 109 [653,1307,3923,5231,10463,17657,31391,47087,52973] forbid core noSupplier tokens edge_109
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=109
    · subst p
      rw [wv_5,bv_109,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 109 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    by_cases howner:p=109
    · subst p
      have hbad:=hleast 5 (by norm_num) (by decide) (by decide) (by decide)
      omega
    · exact False.elim (ctx.noUsed p hp 109 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_109:c=109
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_109_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_109,bv_653,bv_109]
        norm_num
      · rw [wv_109,bv_1307,bv_109]
        norm_num
      · rw [wv_109,bv_3923,bv_109]
        norm_num
      · rw [wv_109,bv_5231,bv_109]
        norm_num
      · rw [wv_109,bv_10463,bv_109]
        norm_num
      · rw [wv_109,bv_17657,bv_109]
        norm_num
      · rw [wv_109,bv_31391,bv_109]
        norm_num
      · rw [wv_109,bv_47087,bv_109]
        norm_num
      · rw [wv_109,bv_52973,bv_109]
        norm_num
    · have hcut:55806 ≤ p:=by
        rw [edge_109_length] at ht
        omega
      apply potential_step_from_cut (cut:=55806) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_109,bv_109]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_109,if_neg h_127]
end E11Forest.Case_donor_109
namespace E11Forest.Case_donor_109
open Finset
def mandatoryRoots:Finset ℕ:={5,11}
def optionalRoots:Finset ℕ:={23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=2) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor_109
namespace E11Forest.Case_donor29_missing_11
open Finset
def seedForbid:List ℕ:=[2,3,7,11,17,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=11 then 1 else
  if p=5 then (1198129881/976562500:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (12883117/12500000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1198129881/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(12883117/12500000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_11:p=11
  · subst p
    exact False.elim (ctx.absent 11 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_11,if_neg h_5,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347] forbid core noSupplier tokens edge_29
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_11:c=11
  · subst c
    exact False.elim (ctx.absent 11 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
    · have hcut:463 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=463) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_11,if_neg h_5,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_donor29_missing_11
namespace E11Forest.Case_donor29_missing_11
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · norm_num [bv_11]
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_11
namespace E11Forest.Case_donor29_missing_23
open Finset
def seedForbid:List ℕ:=[2,3,7,17,23,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=23 then 1 else
  if p=5 then (1198129881/976562500:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=29 then (12883117/12500000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1198129881/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_29:beta 29=(12883117/12500000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_23:p=23
  · subst p
    exact False.elim (ctx.absent 23 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_23,if_neg h_5,if_neg h_11,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347] forbid core noSupplier tokens edge_29
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_23:c=23
  · subst c
    exact False.elim (ctx.absent 23 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
    · have hcut:463 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=463) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_23,if_neg h_5,if_neg h_11,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_donor29_missing_23
namespace E11Forest.Case_donor29_missing_23
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · norm_num [bv_23]
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_23
namespace E11Forest.Case_donor29_missing_31
open Finset
def seedForbid:List ℕ:=[2,3,7,17,31,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=31 then 1 else
  if p=5 then (1198129881/976562500:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (12883117/12500000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1198129881/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(12883117/12500000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_31:p=31
  · subst p
    exact False.elim (ctx.absent 31 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_31,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_43,if_neg h_47,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347] forbid core noSupplier tokens edge_29
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_31:c=31
  · subst c
    exact False.elim (ctx.absent 31 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
    · have hcut:463 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=463) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_31,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_43,if_neg h_47,if_neg h_127]
end E11Forest.Case_donor29_missing_31
namespace E11Forest.Case_donor29_missing_31
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_31
namespace E11Forest.Case_donor29_missing_43
open Finset
def seedForbid:List ℕ:=[2,3,7,17,43,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(13,(3,7,0)),(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (1198129881/976562500:ℚ) else
  if p=11 then (108586373/100000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (12883117/12500000:ℚ) else
  if p=31 then (26337449/25000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (51028807/50000000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1198129881/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(108586373/100000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(12883117/12500000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(26337449/25000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(51028807/50000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_131:beta 131=(10912/10875:ℚ):=by
  change dp rho 131=(10912/10875:ℚ)
  unfold dp rho
  rw [hv_131]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_197:beta 197=(2029632/2046875:ℚ):=by
  change dp rho 197=(2029632/2046875:ℚ)
  unfold dp rho
  rw [hv_197]
  norm_num
theorem bv_263:beta 263=(21824/21875:ℚ):=by
  change dp rho 263=(21824/21875:ℚ)
  unfold dp rho
  rw [hv_263]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(2,43,0),(1,5,0),(1,3,0),(4,5,0),(0,131,0),(1,3,0),(1,5,0),
  (0,197,0),(1,3,0),(5,11,0),(0,263,0),(1,3,0),(4,7,0),(1,7,0),(1,3,0),
  (3,17,0),(1,5,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(1,5,0),(1,17,0),
  (1,3,0),(3,13,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=26:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [131,197,263] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [131,197,263] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347] forbid core noSupplier tokens edge_29
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_11,bv_131,bv_11]
        norm_num
      · rw [wv_11,bv_197,bv_11]
        norm_num
      · rw [wv_11,bv_263,bv_11]
        norm_num
    · have hcut:589 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=589) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
    · have hcut:463 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=463) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:99 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=99) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:487 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=487) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_47,if_neg h_61,if_neg h_127]
end E11Forest.Case_donor29_missing_43
namespace E11Forest.Case_donor29_missing_43
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_43
namespace E11Forest.Case_donor29_missing_47
open Finset
def seedForbid:List ℕ:=[2,3,7,17,47,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=47 then 1 else
  if p=5 then (2391164943/1953125000:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (25711451/25000000:ℚ) else
  if p=31 then (52573483/50000000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=53 then (6260843/6250000:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=71 then (12518379/12500000:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  if p=211 then (100716329/100000000:ℚ) else
  if p=283 then (25088841/25000000:ℚ) else
  if p=421 then (100241251/100000000:ℚ) else
  if p=463 then (20043873/20000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(2391164943/1953125000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(25711451/25000000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(52573483/50000000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_53:beta 53=(6260843/6250000:ℚ):=by
  norm_num [beta]
theorem wv_53:wf rho 53=(102957696/103515625:ℚ):=by
  unfold wf rho
  rw [hv_53]
  norm_num
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(12518379/12500000:ℚ):=by
  norm_num [beta]
theorem wv_71:wf rho 71=(1107072/1109375:ℚ):=by
  unfold wf rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_211:beta 211=(100716329/100000000:ℚ):=by
  norm_num [beta]
theorem wv_211:wf rho 211=(212/211:ℚ):=by
  unfold wf rho
  rw [hv_211]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_283:beta 283=(25088841/25000000:ℚ):=by
  norm_num [beta]
theorem wv_283:wf rho 283=(284/283:ℚ):=by
  unfold wf rho
  rw [hv_283]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_421:beta 421=(100241251/100000000:ℚ):=by
  norm_num [beta]
theorem wv_421:wf rho 421=(422/421:ℚ):=by
  unfold wf rho
  rw [hv_421]
  norm_num
theorem bv_463:beta 463=(20043873/20000000:ℚ):=by
  norm_num [beta]
theorem wv_463:wf rho 463=(464/463:ℚ):=by
  unfold wf rho
  rw [hv_463]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_521:beta 521=(5350848/5421875:ℚ):=by
  change dp rho 521=(5350848/5421875:ℚ)
  unfold dp rho
  rw [hv_521]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_1697:beta 1697=(140368/141375:ℚ):=by
  change dp rho 1697=(140368/141375:ℚ)
  unfold dp rho
  rw [hv_1697]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_2777:beta 2777=(229648/231375:ℚ):=by
  change dp rho 2777=(229648/231375:ℚ)
  unfold dp rho
  rw [hv_2777]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_5051:beta 5051=(417632/420875:ℚ):=by
  change dp rho 5051=(417632/420875:ℚ)
  unfold dp rho
  rw [hv_5051]
  norm_num
theorem bv_5843:beta 5843=(483104/486875:ℚ):=by
  change dp rho 5843=(483104/486875:ℚ)
  unfold dp rho
  rw [hv_5843]
  norm_num
theorem bv_6791:beta 6791=(561472/565875:ℚ):=by
  change dp rho 6791=(561472/565875:ℚ)
  unfold dp rho
  rw [hv_6791]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_7577:beta 7577=(77679552/78921875:ℚ):=by
  change dp rho 7577=(77679552/78921875:ℚ)
  unfold dp rho
  rw [hv_7577]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_10103:beta 10103=(835264/841875:ℚ):=by
  change dp rho 10103=(835264/841875:ℚ)
  unfold dp rho
  rw [hv_10103]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_40751:beta 40751=(417735168/424484375:ℚ):=by
  change dp rho 40751=(417735168/424484375:ℚ)
  unfold dp rho
  rw [hv_40751]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bv_91691:beta 91691=(14451965872128/14923583984375:ℚ):=by
  change dp rho 91691=(14451965872128/14923583984375:ℚ)
  unfold dp rho
  rw [hv_91691]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_47:p=47
  · subst p
    exact False.elim (ctx.absent 47 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_53:p=53
  · subst p
    rw [wv_53,bv_53]
    unfold dp rho
    rw [hv_53]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_71:p=71
  · subst p
    rw [wv_71,bv_71]
    unfold dp rho
    rw [hv_71]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  by_cases h_211:p=211
  · subst p
    rw [wv_211,bv_211]
    unfold dp rho
    rw [hv_211]
    norm_num
  by_cases h_283:p=283
  · subst p
    rw [wv_283,bv_283]
    unfold dp rho
    rw [hv_283]
    norm_num
  by_cases h_421:p=421
  · subst p
    rw [wv_421,bv_421]
    unfold dp rho
    rw [hv_421]
    norm_num
  by_cases h_463:p=463
  · subst p
    rw [wv_463,bv_463]
    unfold dp rho
    rw [hv_463]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_47,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_53,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_211,if_neg h_283,if_neg h_421,if_neg h_463,if_neg h_487]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0),(0,463,0),
  (0,521,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347,463,521] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347,463,521] forbid core noSupplier tokens edge_29
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (0,61,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [61] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [61] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_53:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,211,0)
]
set_option maxRecDepth 4096 in
theorem edge_53_length:edge_53.length=2:=by rfl
set_option maxRecDepth 4096 in
theorem edge_53_checked :
    allEdgeWitnesses 53 [211] forbid core noSupplier tokens edge_53=true:=by
  apply allEdgeWitnesses_of_linear 53 [211] forbid core noSupplier tokens edge_53
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_71:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,283,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_71_length:edge_71.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [283] forbid core noSupplier tokens edge_71=true:=by
  apply allEdgeWitnesses_of_linear 71 [283] forbid core noSupplier tokens edge_71
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
def edge_211:List (ℕ × ℕ × ℕ):=[
  (0,421,0)
]
set_option maxRecDepth 4096 in
theorem edge_211_length:edge_211.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_211_checked :
    allEdgeWitnesses 211 [421] forbid core noSupplier tokens edge_211=true:=by
  apply allEdgeWitnesses_of_linear 211 [421] forbid core noSupplier tokens edge_211
  decide
def edge_283:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,1697,0),(1,31,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),
  (1,11,0),(4,5,0),(1,3,0),(0,6791,0),(1,7,0),(1,3,0),(1,13,0),(1,5,0),
  (1,3,0),(1,61,0),(4,19,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,17,0),
  (4,5,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (1,19,0),(1,7,0),(1,3,0),(1,5,0),(1,43,0),(1,3,0),(4,13,0),(4,5,0),
  (1,3,0),(1,11,0),(4,43,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,7,0),
  (4,7,0),(1,3,0),(1,5,0),(1,19,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),
  (4,19,0),(1,17,0),(1,3,0),(1,29,0),(1,5,0),(1,3,0),(1,181,0),(1,11,0),
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(0,40751,0),
  (1,79,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,131,0),(1,61,0),(1,3,0),
  (1,5,0),(4,41,0),(1,3,0),(4,7,0),(4,5,0),(1,3,0),(1,41,0),(4,11,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,13,0),(1,83,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(1,137,0),(4,5,0),(1,3,0),(4,17,0),(1,97,0),(1,3,0),
  (1,67,0),(1,5,0),(1,3,0),(1,11,0),(1,17,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(1,113,0),(4,5,0),(1,3,0),(4,13,0),(1,7,0),(1,3,0),(1,23,0),
  (1,5,0),(1,3,0),(1,43,0),(4,31,0),(1,3,0),(1,5,0),(4,127,0),(1,3,0),
  (4,43,0),(1,11,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),(1,109,0),(1,5,0),
  (1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,149,0),
  (1,13,0),(1,3,0),(1,19,0),(1,211,0),(1,3,0),(1,73,0),(1,5,0),(1,3,0),
  (1,7,0),(1,101,0),(1,3,0),(1,5,0),(4,157,0),(1,3,0),(1,31,0),(1,7,0),
  (1,3,0),(0,91691,0),(1,11,0),(1,3,0),(1,47,0),(1,5,0),(1,3,0),(4,7,0),
  (1,41,0),(1,3,0),(1,5,0),(1,67,0),(1,3,0),(1,7,0),(1,37,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_283_length:edge_283.length=176:=by rfl
set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [1697,6791,40751,91691] forbid core noSupplier tokens edge_283=true:=by
  apply allEdgeWitnesses_of_linear 283 [1697,6791,40751,91691] forbid core noSupplier tokens edge_283
  decide
def edge_421:List (ℕ × ℕ × ℕ):=[
  (1,29,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(0,5051,0),(1,71,0),(1,3,0),
  (0,7577,0),(4,5,0),(1,3,0),(0,10103,0),(1,5,0),(1,3,0),(1,73,0),(1,19,0),
  (1,3,0),(1,5,0),(1,17,0),(1,3,0),(4,7,0),(4,11,0),(1,3,0),(1,11,0),
  (1,7,0),(1,3,0),(1,127,0),(1,5,0),(1,3,0),(1,13,0),(1,43,0),(1,3,0),
  (1,5,0),(4,17,0),(1,3,0),(1,17,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,5,0),(1,3,0),(4,5,0),(1,7,0),(1,3,0),(1,5,0),
  (4,7,0),(1,3,0),(1,23,0),(4,13,0),(1,3,0),(1,19,0),(4,5,0),(1,3,0),
  (1,11,0),(1,5,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_421_length:edge_421.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_421_checked :
    allEdgeWitnesses 421 [5051,7577,10103] forbid core noSupplier tokens edge_421=true:=by
  apply allEdgeWitnesses_of_linear 421 [5051,7577,10103] forbid core noSupplier tokens edge_421
  decide
def edge_463:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,2777,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (1,13,0),(1,47,0),(1,3,0),(1,41,0),(4,13,0),(1,3,0),(1,17,0),(1,5,0),
  (1,3,0),(1,7,0),(1,73,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,71,0),
  (1,7,0),(1,3,0),(1,23,0),(1,11,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,19,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,13,0),
  (1,17,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),
  (1,47,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_463_length:edge_463.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [2777] forbid core noSupplier tokens edge_463=true:=by
  apply allEdgeWitnesses_of_linear 463 [2777] forbid core noSupplier tokens edge_463
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(0,5843,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [5843] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [5843] forbid core noSupplier tokens edge_487
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_47:c=47
  · subst c
    exact False.elim (ctx.absent 47 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
      · rw [wv_29,bv_463,bv_29]
        norm_num
      · rw [wv_29,bv_521,bv_29]
        norm_num
    · have hcut:913 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · have hcut:109 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=109) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_53:c=53
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_53_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_53,bv_211,bv_53]
      norm_num
    · have hcut:281 ≤ p:=by
        rw [edge_53_length] at ht
        omega
      apply potential_step_from_cut (cut:=281) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_53,bv_53]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_71:c=71
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_71_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_71,bv_283,bv_71]
      norm_num
    · have hcut:564 ≤ p:=by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut:=564) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71,bv_71]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  by_cases h_211:c=211
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_211_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_211,bv_421,bv_211]
      norm_num
    · have hcut:831 ≤ p:=by
        rw [edge_211_length] at ht
        omega
      apply potential_step_from_cut (cut:=831) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_211,bv_211]
      norm_num
  by_cases h_283:c=283
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_283,bv_1697,bv_283]
        norm_num
      · rw [wv_283,bv_6791,bv_283]
        norm_num
      · rw [wv_283,bv_40751,bv_283]
        norm_num
      · rw [wv_283,bv_91691,bv_283]
        norm_num
    · have hcut:99999 ≤ p:=by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut:=99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283,bv_283]
      norm_num
  by_cases h_421:c=421
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_421_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_421,bv_5051,bv_421]
        norm_num
      · rw [wv_421,bv_7577,bv_421]
        norm_num
      · rw [wv_421,bv_10103,bv_421]
        norm_num
    · have hcut:53874 ≤ p:=by
        rw [edge_421_length] at ht
        omega
      apply potential_step_from_cut (cut:=53874) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_421,bv_421]
      norm_num
  by_cases h_463:c=463
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_463,bv_2777,bv_463]
      norm_num
    · have hcut:59261 ≤ p:=by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut:=59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463,bv_463]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_487,bv_5843,bv_487]
      norm_num
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_47,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_53,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_211,if_neg h_283,if_neg h_421,if_neg h_463,if_neg h_487]
end E11Forest.Case_donor29_missing_47
namespace E11Forest.Case_donor29_missing_47
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · norm_num [bv_47]
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_47
namespace E11Forest.Case_donor29_missing_61
open Finset
def seedForbid:List ℕ:=[2,3,7,17,61,67,83,331,661]
def core:List ℕ:=[5,29]
def noSupplier:List ℕ:=[]
def spent:ℕ:=2
def tokens:ℕ:=5
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(79,(6,5,29)),(157,(3,79,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=5 then (1198129881/976562500:ℚ) else
  if p=11 then (55387569/50000000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (12883117/12500000:ℚ) else
  if p=31 then (12929293/12500000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=127 then (100791163/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(1198129881/976562500:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(55387569/50000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(12883117/12500000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(12929293/12500000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(68638464/68359375:ℚ):=by
  change dp rho 53=(68638464/68359375:ℚ)
  unfold dp rho
  rw [hv_53]
  norm_num
theorem bv_71:beta 71=(738048/734375:ℚ):=by
  change dp rho 71=(738048/734375:ℚ)
  unfold dp rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(100791163/100000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(11408/11375:ℚ):=by
  change dp rho 137=(11408/11375:ℚ)
  unfold dp rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(14384/14375:ℚ):=by
  change dp rho 173=(14384/14375:ℚ)
  unfold dp rho
  rw [hv_173]
  norm_num
theorem bv_257:beta 257=(21328/21375:ℚ):=by
  change dp rho 257=(21328/21375:ℚ)
  unfold dp rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(23312/23375:ℚ):=by
  change dp rho 281=(23312/23375:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(28768/28875:ℚ):=by
  change dp rho 347=(28768/28875:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_557:beta 557=(5719872/5796875:ℚ):=by
  change dp rho 557=(5719872/5796875:ℚ)
  unfold dp rho
  rw [hv_557]
  norm_num
theorem bv_563:beta 563=(46624/46875:ℚ):=by
  change dp rho 563=(46624/46875:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_743:beta 743=(61504/61875:ℚ):=by
  change dp rho 743=(61504/61875:ℚ)
  unfold dp rho
  rw [hv_743]
  norm_num
theorem bv_761:beta 761=(62992/63375:ℚ):=by
  change dp rho 761=(62992/63375:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(7934016/8046875:ℚ):=by
  change dp rho 773=(7934016/8046875:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(85312/85875:ℚ):=by
  change dp rho 1031=(85312/85875:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1523:beta 1523=(125984/126875:ℚ):=by
  change dp rho 1523=(125984/126875:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(170624/171875:ℚ):=by
  change dp rho 2063=(170624/171875:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_4127:beta 4127=(341248/343875:ℚ):=by
  change dp rho 4127=(341248/343875:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4643:beta 4643=(5902907904/6044921875:ℚ):=by
  change dp rho 4643=(5902907904/6044921875:ℚ)
  unfold dp rho
  rw [hv_4643]
  norm_num
theorem bv_6857:beta 6857=(8717084928/8927734375:ℚ):=by
  change dp rho 6857=(8717084928/8927734375:ℚ)
  unfold dp rho
  rw [hv_6857]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_18287:beta 18287=(187464192/190484375:ℚ):=by
  change dp rho 18287=(187464192/190484375:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_27431:beta 27431=(34868339712/35716796875:ℚ):=by
  change dp rho 27431=(34868339712/35716796875:ℚ)
  unfold dp rho
  rw [hv_27431]
  norm_num
theorem bv_48767:beta 48767=(4031488/4063875:ℚ):=by
  change dp rho 48767=(4031488/4063875:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_127]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_11:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,43,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_11_length:edge_11.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_11_checked :
    allEdgeWitnesses 11 [43] forbid core noSupplier tokens edge_11=true:=by
  apply allEdgeWitnesses_of_linear 11 [43] forbid core noSupplier tokens edge_11
  decide
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347] forbid core noSupplier tokens edge_29
  decide
def edge_31:List (ℕ × ℕ × ℕ):=[
  (2,61,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),
  (0,557,0),(4,5,0),(1,3,0),(0,743,0),(1,5,0),(1,3,0),(4,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_31_length:edge_31.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_31_checked :
    allEdgeWitnesses 31 [557,743] forbid core noSupplier tokens edge_31=true:=by
  apply allEdgeWitnesses_of_linear 31 [557,743] forbid core noSupplier tokens edge_31
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(0,4643,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127,4643] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563] forbid core noSupplier tokens edge_47
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(0,6857,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(0,27431,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=210:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,6857,18287,27431,48767] forbid core noSupplier tokens edge_127
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_11_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · have hcut:86 ≤ p:=by
        rw [edge_11_length] at ht
        omega
      apply potential_step_from_cut (cut:=86) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_11,bv_11]
      norm_num
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_137,bv_23]
      norm_num
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
    · have hcut:463 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=463) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_31_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_31,bv_557,bv_31]
        norm_num
      · rw [wv_31,bv_743,bv_31]
        norm_num
    · have hcut:991 ≤ p:=by
        rw [edge_31_length] at ht
        omega
      apply potential_step_from_cut (cut:=991) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_31,bv_31]
      norm_num
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
      · rw [wv_43,bv_4643,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_6857,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_27431,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:53592 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=53592) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_127]
end E11Forest.Case_donor29_missing_61
namespace E11Forest.Case_donor29_missing_61
open Finset
def mandatoryRoots:Finset ℕ:={5}
def optionalRoots:Finset ℕ:={11,23,47,53,71}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_singleton] at hp
  rcases hp with rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_insert,mem_singleton] at hpF
  rcases hpF with rfl | rfl | rfl | rfl | rfl
  · norm_num [bv_11]
  · norm_num [bv_23]
  · norm_num [bv_47]
  · norm_num [bv_53]
  · norm_num [bv_71]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_53,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_donor29_missing_61
namespace E11Forest.Case_seeded_missing_71
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,71,83,331,661]
def core:List ℕ:=[5,11,23,29,31,43,47,61]
def noSupplier:List ℕ:=[]
def spent:ℕ:=5
def tokens:ℕ:=2
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(53,(7,3,0)),(79,(6,5,29)),(157,(3,79,0)),(179,(6,5,29)),(197,(6,11,43)),(211,(3,53,0)),(239,(6,5,29)),(251,(3,7,0)),(283,(3,71,0)),(307,(3,7,0)),(337,(5,13,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(199/200:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=53 then 1 else
  if p=71 then 1 else
  if p=5 then (15410188467/12500000000:ℚ) else
  if p=11 then (30555289233/27500000000:ℚ) else
  if p=23 then (104348731/100000000:ℚ) else
  if p=29 then (25812711/25000000:ℚ) else
  if p=31 then (101861123/96875000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (20357243/20000000:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=127 then (50394709/50000000:ℚ) else
  if p=137 then (12562923/12500000:ℚ) else
  if p=173 then (50155351/50000000:ℚ) else
  if p=191 then (100022943/100000000:ℚ) else
  if p=257 then (99935767/100000000:ℚ) else
  if p=367 then (50205643/50000000:ℚ) else
  if p=463 then (20043873/20000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  if p=547 then (100276481/100000000:ℚ) else
  if p=691 then (5011769/5000000:ℚ) else
  if p=733 then (100138429/100000000:ℚ) else
  if p=751 then (100166501/100000000:ℚ) else
  if p=1093 then (50046747/50000000:ℚ) else
  if p=1381 then (100090531/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(15410188467/12500000000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(597/500:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(30555289233/27500000000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(597/550:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104348731/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(597/575:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(25812711/25000000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(597/580:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(101861123/96875000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(20357243/20000000:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(1194/1175:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_127:beta 127=(50394709/50000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_137:beta 137=(12562923/12500000:ℚ):=by
  norm_num [beta]
theorem wv_137:wf rho 137=(13731/13700:ℚ):=by
  unfold wf rho
  rw [hv_137]
  norm_num
theorem bv_173:beta 173=(50155351/50000000:ℚ):=by
  norm_num [beta]
theorem wv_173:wf rho 173=(17313/17300:ℚ):=by
  unfold wf rho
  rw [hv_173]
  norm_num
theorem bv_191:beta 191=(100022943/100000000:ℚ):=by
  norm_num [beta]
theorem wv_191:wf rho 191=(4776/4775:ℚ):=by
  unfold wf rho
  rw [hv_191]
  norm_num
theorem bv_257:beta 257=(99935767/100000000:ℚ):=by
  norm_num [beta]
theorem wv_257:wf rho 257=(25671/25700:ℚ):=by
  unfold wf rho
  rw [hv_257]
  norm_num
theorem bv_281:beta 281=(9353/9350:ℚ):=by
  change dp rho 281=(9353/9350:ℚ)
  unfold dp rho
  rw [hv_281]
  norm_num
theorem bv_347:beta 347=(5771/5775:ℚ):=by
  change dp rho 347=(5771/5775:ℚ)
  unfold dp rho
  rw [hv_347]
  norm_num
theorem bv_367:beta 367=(50205643/50000000:ℚ):=by
  norm_num [beta]
theorem wv_367:wf rho 367=(368/367:ℚ):=by
  unfold wf rho
  rw [hv_367]
  norm_num
theorem bv_463:beta 463=(20043873/20000000:ℚ):=by
  norm_num [beta]
theorem wv_463:wf rho 463=(464/463:ℚ):=by
  unfold wf rho
  rw [hv_463]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_521:beta 521=(3445287/3470000:ℚ):=by
  change dp rho 521=(3445287/3470000:ℚ)
  unfold dp rho
  rw [hv_521]
  norm_num
theorem bv_547:beta 547=(100276481/100000000:ℚ):=by
  norm_num [beta]
theorem wv_547:wf rho 547=(548/547:ℚ):=by
  unfold wf rho
  rw [hv_547]
  norm_num
theorem bv_563:beta 563=(9353/9375:ℚ):=by
  change dp rho 563=(9353/9375:ℚ)
  unfold dp rho
  rw [hv_563]
  norm_num
theorem bv_691:beta 691=(5011769/5000000:ℚ):=by
  norm_num [beta]
theorem wv_691:wf rho 691=(692/691:ℚ):=by
  unfold wf rho
  rw [hv_691]
  norm_num
theorem bv_733:beta 733=(100138429/100000000:ℚ):=by
  norm_num [beta]
theorem wv_733:wf rho 733=(734/733:ℚ):=by
  unfold wf rho
  rw [hv_733]
  norm_num
theorem bv_751:beta 751=(100166501/100000000:ℚ):=by
  norm_num [beta]
theorem wv_751:wf rho 751=(752/751:ℚ):=by
  unfold wf rho
  rw [hv_751]
  norm_num
theorem bv_761:beta 761=(25273/25350:ℚ):=by
  change dp rho 761=(25273/25350:ℚ)
  unfold dp rho
  rw [hv_761]
  norm_num
theorem bv_773:beta 773=(5108529/5150000:ℚ):=by
  change dp rho 773=(5108529/5150000:ℚ)
  unfold dp rho
  rw [hv_773]
  norm_num
theorem bv_1031:beta 1031=(17114/17175:ℚ):=by
  change dp rho 1031=(17114/17175:ℚ)
  unfold dp rho
  rw [hv_1031]
  norm_num
theorem bv_1093:beta 1093=(50046747/50000000:ℚ):=by
  norm_num [beta]
theorem wv_1093:wf rho 1093=(1094/1093:ℚ):=by
  unfold wf rho
  rw [hv_1093]
  norm_num
theorem bv_1381:beta 1381=(100090531/100000000:ℚ):=by
  norm_num [beta]
theorem wv_1381:wf rho 1381=(1382/1381:ℚ):=by
  unfold wf rho
  rw [hv_1381]
  norm_num
theorem bv_1523:beta 1523=(25273/25375:ℚ):=by
  change dp rho 1523=(25273/25375:ℚ)
  unfold dp rho
  rw [hv_1523]
  norm_num
theorem bv_2063:beta 2063=(34228/34375:ℚ):=by
  change dp rho 2063=(34228/34375:ℚ)
  unfold dp rho
  rw [hv_2063]
  norm_num
theorem bv_2777:beta 2777=(92137/92550:ℚ):=by
  change dp rho 2777=(92137/92550:ℚ)
  unfold dp rho
  rw [hv_2777]
  norm_num
theorem bv_3083:beta 3083=(51143/51375:ℚ):=by
  change dp rho 3083=(51143/51375:ℚ)
  unfold dp rho
  rw [hv_3083]
  norm_num
theorem bv_4127:beta 4127=(68456/68775:ℚ):=by
  change dp rho 4127=(68456/68775:ℚ)
  unfold dp rho
  rw [hv_4127]
  norm_num
theorem bv_4397:beta 4397=(145867/146550:ℚ):=by
  change dp rho 4397=(145867/146550:ℚ)
  unfold dp rho
  rw [hv_4397]
  norm_num
theorem bv_4583:beta 4583=(76018/76375:ℚ):=by
  change dp rho 4583=(76018/76375:ℚ)
  unfold dp rho
  rw [hv_4583]
  norm_num
theorem bv_5843:beta 5843=(96913/97375:ℚ):=by
  change dp rho 5843=(96913/97375:ℚ)
  unfold dp rho
  rw [hv_5843]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bv_13751:beta 13751=(22691373/22917500:ℚ):=by
  change dp rho 13751=(22691373/22917500:ℚ)
  unfold dp rho
  rw [hv_13751]
  norm_num
theorem bv_18287:beta 18287=(15087981/15238750:ℚ):=by
  change dp rho 18287=(15087981/15238750:ℚ)
  unfold dp rho
  rw [hv_18287]
  norm_num
theorem bv_26387:beta 26387=(87082599/87955000:ℚ):=by
  change dp rho 26387=(87082599/87955000:ℚ)
  unfold dp rho
  rw [hv_26387]
  norm_num
theorem bv_36671:beta 36671=(608144/611175:ℚ):=by
  change dp rho 36671=(608144/611175:ℚ)
  unfold dp rho
  rw [hv_36671]
  norm_num
theorem bv_48767:beta 48767=(808736/812775:ℚ):=by
  change dp rho 48767=(808736/812775:ℚ)
  unfold dp rho
  rw [hv_48767]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_53:p=53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_71:p=71
  · subst p
    exact False.elim (ctx.absent 71 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  by_cases h_137:p=137
  · subst p
    rw [wv_137,bv_137]
    unfold dp rho
    rw [hv_137]
    norm_num
  by_cases h_173:p=173
  · subst p
    rw [wv_173,bv_173]
    unfold dp rho
    rw [hv_173]
    norm_num
  by_cases h_191:p=191
  · subst p
    rw [wv_191,bv_191]
    unfold dp rho
    rw [hv_191]
    norm_num
  by_cases h_257:p=257
  · subst p
    rw [wv_257,bv_257]
    unfold dp rho
    rw [hv_257]
    norm_num
  by_cases h_367:p=367
  · subst p
    rw [wv_367,bv_367]
    unfold dp rho
    rw [hv_367]
    norm_num
  by_cases h_463:p=463
  · subst p
    rw [wv_463,bv_463]
    unfold dp rho
    rw [hv_463]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  by_cases h_547:p=547
  · subst p
    rw [wv_547,bv_547]
    unfold dp rho
    rw [hv_547]
    norm_num
  by_cases h_691:p=691
  · subst p
    rw [wv_691,bv_691]
    unfold dp rho
    rw [hv_691]
    norm_num
  by_cases h_733:p=733
  · subst p
    rw [wv_733,bv_733]
    unfold dp rho
    rw [hv_733]
    norm_num
  by_cases h_751:p=751
  · subst p
    rw [wv_751,bv_751]
    unfold dp rho
    rw [hv_751]
    norm_num
  by_cases h_1093:p=1093
  · subst p
    rw [wv_1093,bv_1093]
    unfold dp rho
    rw [hv_1093]
    norm_num
  by_cases h_1381:p=1381
  · subst p
    rw [wv_1381,bv_1381]
    unfold dp rho
    rw [hv_1381]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_53,if_neg h_71,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127,if_neg h_137,if_neg h_173,if_neg h_191,if_neg h_257,if_neg h_367,if_neg h_463,if_neg h_487,if_neg h_547,if_neg h_691,if_neg h_733,if_neg h_751,if_neg h_1093,if_neg h_1381]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(0,137,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(0,367,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=8:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [137,367] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [137,367] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(0,173,0),(1,3,0),(1,17,0),(0,347,0),(1,3,0),(0,463,0),
  (0,521,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=11:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [173,347,463,521] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [173,347,463,521] forbid core noSupplier tokens edge_29
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,257,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (0,773,0),(4,5,0),(1,3,0),(0,1031,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(0,2063,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(0,4127,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(7,3,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [257,773,1031,2063,4127] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [257,773,1031,2063,4127] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(0,281,0),(1,3,0),(1,7,0),(0,563,0),(1,3,0),(0,751,0),
  (1,5,0),(1,3,0),(4,11,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=12:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [281,563,751] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [281,563,751] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(0,761,0),(1,5,0),(1,3,0),(0,1523,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(7,3,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(0,18287,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(7,3,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(0,48767,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0),(3,211,0),(1,3,0),(4,71,0),(1,5,0),(1,3,0),(1,83,0),
  (4,7,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(1,113,0),(1,13,0),(1,3,0),
  (4,5,0),(1,137,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,23,0),(1,11,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,61,0),(1,3,0),(1,47,0),
  (1,41,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(4,41,0),(1,43,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(4,7,0),(1,179,0),(1,3,0),(1,239,0),(1,7,0),
  (1,3,0),(1,19,0),(1,5,0),(1,3,0),(4,29,0),(1,13,0),(1,3,0),(1,5,0),
  (1,11,0),(1,3,0),(1,73,0),(4,67,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (4,7,0),(1,5,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,41,0),(3,283,0),(1,3,0),(1,191,0),(4,11,0),(1,3,0),(1,13,0),
  (1,5,0),(1,3,0),(1,7,0),(4,73,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (4,11,0),(1,7,0),(1,3,0),(1,23,0),(1,13,0),(1,3,0),(4,101,0),(1,5,0),
  (1,3,0),(4,17,0),(3,307,0),(1,3,0),(1,5,0),(1,71,0),(1,3,0),(1,7,0),
  (1,107,0),(1,3,0),(1,19,0),(4,79,0),(1,3,0),(1,37,0),(1,5,0),(1,3,0),
  (4,107,0),(1,17,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,13,0),(4,41,0),
  (1,3,0),(1,79,0),(1,11,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,31,0),
  (3,337,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,11,0),(4,7,0),(1,3,0),
  (4,5,0),(1,23,0),(1,3,0),(1,157,0),(1,5,0),(1,3,0),(4,13,0),(1,29,0),
  (1,3,0),(1,5,0),(1,37,0),(1,3,0),(4,7,0),(3,179,0),(1,3,0),(1,61,0),
  (1,7,0),(1,3,0),(1,137,0),(1,5,0),(1,3,0),(1,13,0),(1,31,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,17,0),(1,3,0),(1,7,0),(1,43,0),
  (1,3,0),(1,67,0),(1,5,0),(1,3,0),(1,29,0),(1,7,0),(1,3,0),(1,5,0),
  (4,5,0),(1,3,0),(4,43,0),(1,139,0),(1,3,0),(1,17,0),(1,19,0),(1,3,0),
  (1,173,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=393:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [761,1523,18287,48767] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [761,1523,18287,48767] forbid core noSupplier tokens edge_127
  decide
def edge_137:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,547,0)
]
set_option maxRecDepth 4096 in
theorem edge_137_length:edge_137.length=2:=by rfl
set_option maxRecDepth 4096 in
theorem edge_137_checked :
    allEdgeWitnesses 137 [547] forbid core noSupplier tokens edge_137=true:=by
  apply allEdgeWitnesses_of_linear 137 [547] forbid core noSupplier tokens edge_137
  decide
def edge_173:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,691,0)
]
set_option maxRecDepth 4096 in
theorem edge_173_length:edge_173.length=2:=by rfl
set_option maxRecDepth 4096 in
theorem edge_173_checked :
    allEdgeWitnesses 173 [691] forbid core noSupplier tokens edge_173=true:=by
  apply allEdgeWitnesses_of_linear 173 [691] forbid core noSupplier tokens edge_173
  decide
def edge_191:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,23,0),(1,29,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(4,11,0),(0,4583,0),(1,3,0),(4,7,0),(1,17,0),(1,3,0),
  (1,43,0),(1,5,0),(1,3,0),(4,5,0),(1,13,0),(1,3,0),(1,5,0),(1,89,0),
  (1,3,0),(4,13,0),(7,3,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,17,0),
  (1,5,0),(1,3,0),(1,29,0),(0,13751,0),(1,3,0),(1,5,0),(4,13,0),(1,3,0),
  (4,41,0),(1,61,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(1,13,0),(1,5,0),
  (1,3,0),(1,71,0),(1,7,0),(1,3,0),(1,5,0),(7,3,0),(1,3,0),(4,7,0),
  (4,19,0),(1,3,0),(1,31,0),(1,13,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,17,0),(1,3,0),(1,5,0),(4,23,0),(1,3,0),(1,37,0),(1,7,0),
  (1,3,0),(1,23,0),(4,5,0),(1,3,0),(1,67,0),(1,5,0),(1,3,0),(4,5,0),
  (7,3,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(1,167,0),(1,3,0),
  (4,89,0),(1,31,0),(1,3,0),(1,113,0),(1,5,0),(1,3,0),(1,11,0),(0,36671,0),
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,41,0),(1,47,0),(1,3,0),(4,13,0),
  (1,19,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,5,0),(1,109,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,73,0),(1,11,0),(1,3,0),(1,131,0),(1,23,0),
  (1,3,0),(1,29,0),(1,5,0),(1,3,0),(1,13,0),(4,7,0),(1,3,0),(1,5,0),
  (4,43,0),(1,3,0),(1,163,0),(4,11,0),(1,3,0),(1,17,0),(1,7,0),(1,3,0),
  (1,59,0),(1,5,0),(1,3,0),(4,5,0),(4,47,0),(1,3,0),(1,5,0),(1,67,0),
  (1,3,0),(1,43,0),(1,233,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,31,0),
  (1,5,0),(1,3,0),(4,5,0),(1,7,0),(1,3,0),(1,5,0),(4,53,0),(1,3,0),
  (1,11,0),(1,19,0),(1,3,0),(1,13,0),(4,5,0),(1,3,0),(4,167,0),(1,5,0),
  (1,3,0),(1,7,0),(1,83,0),(1,3,0),(1,5,0),(4,29,0),(1,3,0),(4,11,0),
  (1,7,0),(1,3,0),(1,101,0),(1,29,0),(1,3,0),(1,37,0),(1,5,0),(1,3,0),
  (1,17,0),(1,227,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(1,7,0),(1,71,0),
  (1,3,0),(1,11,0),(4,5,0),(1,3,0),(3,197,0),(1,5,0),(1,3,0),(1,19,0),
  (4,67,0),(1,3,0),(1,5,0),(1,149,0),(1,3,0),(4,103,0),(1,107,0),(1,3,0),
  (1,29,0),(1,97,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,5,0),(1,11,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(4,13,0),(1,137,0),(1,3,0),(1,41,0),
  (1,61,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,103,0),(4,7,0),(1,3,0),
  (1,5,0),(4,13,0),(1,3,0),(1,17,0),(4,79,0),(1,3,0),(3,239,0),(1,7,0),
  (1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,31,0),(4,41,0),(1,3,0),(1,5,0),
  (1,11,0),(1,3,0),(3,251,0),(4,7,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),
  (1,19,0),(1,5,0),(1,3,0),(1,11,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_191_length:edge_191.length=261:=by rfl
set_option maxRecDepth 4096 in
theorem edge_191_checked :
    allEdgeWitnesses 191 [4583,13751,36671] forbid core noSupplier tokens edge_191=true:=by
  apply allEdgeWitnesses_of_linear 191 [4583,13751,36671] forbid core noSupplier tokens edge_191
  decide
def edge_257:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,13,0),(1,23,0),(1,3,0),(1,7,0),(0,3083,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_257_length:edge_257.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_257_checked :
    allEdgeWitnesses 257 [3083] forbid core noSupplier tokens edge_257=true:=by
  apply allEdgeWitnesses_of_linear 257 [3083] forbid core noSupplier tokens edge_257
  decide
def edge_367:List (ℕ × ℕ × ℕ):=[
  (0,733,0)
]
set_option maxRecDepth 4096 in
theorem edge_367_length:edge_367.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_367_checked :
    allEdgeWitnesses 367 [733] forbid core noSupplier tokens edge_367=true:=by
  apply allEdgeWitnesses_of_linear 367 [733] forbid core noSupplier tokens edge_367
  decide
def edge_463:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,2777,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (1,13,0),(1,47,0),(1,3,0),(1,41,0),(4,13,0),(1,3,0),(1,17,0),(1,5,0),
  (1,3,0),(1,7,0),(1,73,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,71,0),
  (1,7,0),(1,3,0),(1,23,0),(1,11,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,19,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,13,0),
  (1,17,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),
  (1,47,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_463_length:edge_463.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [2777] forbid core noSupplier tokens edge_463=true:=by
  apply allEdgeWitnesses_of_linear 463 [2777] forbid core noSupplier tokens edge_463
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(0,5843,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [5843] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [5843] forbid core noSupplier tokens edge_487
  decide
def edge_547:List (ℕ × ℕ × ℕ):=[
  (0,1093,0)
]
set_option maxRecDepth 4096 in
theorem edge_547_length:edge_547.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_547_checked :
    allEdgeWitnesses 547 [1093] forbid core noSupplier tokens edge_547=true:=by
  apply allEdgeWitnesses_of_linear 547 [1093] forbid core noSupplier tokens edge_547
  decide
def edge_691:List (ℕ × ℕ × ℕ):=[
  (0,1381,0)
]
set_option maxRecDepth 4096 in
theorem edge_691_length:edge_691.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_691_checked :
    allEdgeWitnesses 691 [1381] forbid core noSupplier tokens edge_691=true:=by
  apply allEdgeWitnesses_of_linear 691 [1381] forbid core noSupplier tokens edge_691
  decide
def edge_733:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(0,4397,0),(1,11,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),
  (1,79,0),(1,107,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),(1,11,0),(1,5,0),
  (1,3,0),(0,26387,0),(1,7,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,151,0),
  (1,67,0),(1,3,0),(7,3,0),(4,7,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),
  (1,7,0),(4,17,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(4,13,0),(1,7,0),
  (1,3,0),(1,23,0),(1,13,0),(1,3,0),(1,41,0),(1,5,0),(1,3,0),(1,11,0),
  (1,29,0),(1,3,0),(1,5,0),(4,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),
  (4,19,0),(4,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(4,7,0),(1,17,0),
  (1,3,0),(1,5,0),(4,67,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_733_length:edge_733.length=68:=by rfl
set_option maxRecDepth 4096 in
theorem edge_733_checked :
    allEdgeWitnesses 733 [4397,26387] forbid core noSupplier tokens edge_733=true:=by
  apply allEdgeWitnesses_of_linear 733 [4397,26387] forbid core noSupplier tokens edge_733
  decide
def edge_751:List (ℕ × ℕ × ℕ):=[
  (1,19,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_751_length:edge_751.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [] forbid core noSupplier tokens edge_751=true:=by
  apply allEdgeWitnesses_of_linear 751 [] forbid core noSupplier tokens edge_751
  decide
def edge_1093:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(1,79,0),(1,7,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),
  (1,103,0),(4,5,0),(1,3,0),(1,17,0),(1,157,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,41,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,23,0),
  (1,7,0),(1,3,0),(7,3,0),(1,97,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (1,13,0),(4,17,0),(1,3,0),(1,5,0),(1,29,0),(1,3,0),(1,7,0),(1,11,0),
  (1,3,0),(4,7,0),(4,43,0),(1,3,0),(4,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_1093_length:edge_1093.length=45:=by rfl
set_option maxRecDepth 4096 in
theorem edge_1093_checked :
    allEdgeWitnesses 1093 [] forbid core noSupplier tokens edge_1093=true:=by
  apply allEdgeWitnesses_of_linear 1093 [] forbid core noSupplier tokens edge_1093
  decide
def edge_1381:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_1381_length:edge_1381.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_1381_checked :
    allEdgeWitnesses 1381 [] forbid core noSupplier tokens edge_1381=true:=by
  apply allEdgeWitnesses_of_linear 1381 [] forbid core noSupplier tokens edge_1381
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_53:c=53
  · subst c
    exact False.elim (ctx.absent 53 hc (by decide))
  by_cases h_71:c=71
  · subst c
    exact False.elim (ctx.absent 71 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    by_cases howner:p=43
    · subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · exact False.elim (ctx.noUsed p hp 43 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_23,bv_137,bv_23]
        norm_num
      · rw [wv_23,bv_367,bv_23]
        norm_num
    · have hcut:399 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=399) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_29,bv_173,bv_29]
        norm_num
      · rw [wv_29,bv_347,bv_29]
        norm_num
      · rw [wv_29,bv_463,bv_29]
        norm_num
      · rw [wv_29,bv_521,bv_29]
        norm_num
    · have hcut:645 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=645) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    by_cases howner:p=61
    · subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · exact False.elim (ctx.noUsed p hp 61 (by decide) 31
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · rw [wv_43,bv_257,bv_43]
        norm_num
      · rw [wv_43,bv_773,bv_43]
        norm_num
      · rw [wv_43,bv_1031,bv_43]
        norm_num
      · rw [wv_43,bv_2063,bv_43]
        norm_num
      · rw [wv_43,bv_4127,bv_43]
        norm_num
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_47,bv_281,bv_47]
        norm_num
      · rw [wv_47,bv_563,bv_47]
        norm_num
      · rw [wv_47,bv_751,bv_47]
        norm_num
    · have hcut:1203 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=1203) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [wv_127,bv_761,bv_127]
        norm_num
      · rw [wv_127,bv_1523,bv_127]
        norm_num
      · rw [wv_127,bv_18287,bv_127]
        norm_num
      · rw [wv_127,bv_48767,bv_127]
        norm_num
    · have hcut:99968 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  by_cases h_137:c=137
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_137_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_137,bv_547,bv_137]
      norm_num
    · have hcut:725 ≤ p:=by
        rw [edge_137_length] at ht
        omega
      apply potential_step_from_cut (cut:=725) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_137,bv_137]
      norm_num
  by_cases h_173:c=173
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_173_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_173,bv_691,bv_173]
      norm_num
    · have hcut:851 ≤ p:=by
        rw [edge_173_length] at ht
        omega
      apply potential_step_from_cut (cut:=851) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_173,bv_173]
      norm_num
  by_cases h_191:c=191
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_191_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl
      · rw [wv_191,bv_4583,bv_191]
        norm_num
      · rw [wv_191,bv_13751,bv_191]
        norm_num
      · rw [wv_191,bv_36671,bv_191]
        norm_num
    · have hcut:99993 ≤ p:=by
        rw [edge_191_length] at ht
        omega
      apply potential_step_from_cut (cut:=99993) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_191,bv_191]
      norm_num
  by_cases h_257:c=257
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_257_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_257,bv_3083,bv_257]
      norm_num
    · have hcut:4111 ≤ p:=by
        rw [edge_257_length] at ht
        omega
      apply potential_step_from_cut (cut:=4111) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_257,bv_257]
      norm_num
  by_cases h_367:c=367
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_367_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_367,bv_733,bv_367]
      norm_num
    · have hcut:1446 ≤ p:=by
        rw [edge_367_length] at ht
        omega
      apply potential_step_from_cut (cut:=1446) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_367,bv_367]
      norm_num
  by_cases h_463:c=463
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_463,bv_2777,bv_463]
      norm_num
    · have hcut:59261 ≤ p:=by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut:=59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463,bv_463]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_487,bv_5843,bv_487]
      norm_num
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  by_cases h_547:c=547
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_547_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_547,bv_1093,bv_547]
      norm_num
    · have hcut:2141 ≤ p:=by
        rw [edge_547_length] at ht
        omega
      apply potential_step_from_cut (cut:=2141) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_547,bv_547]
      norm_num
  by_cases h_691:c=691
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_691_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_691,bv_1381,bv_691]
      norm_num
    · have hcut:2211 ≤ p:=by
        rw [edge_691_length] at ht
        omega
      apply potential_step_from_cut (cut:=2211) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_691,bv_691]
      norm_num
  by_cases h_733:c=733
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_733_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_733,bv_4397,bv_733]
        norm_num
      · rw [wv_733,bv_26387,bv_733]
        norm_num
    · have hcut:99970 ≤ p:=by
        rw [edge_733_length] at ht
        omega
      apply potential_step_from_cut (cut:=99970) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_733,bv_733]
      norm_num
  by_cases h_751:c=751
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:6007 ≤ p:=by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut:=6007) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751,bv_751]
      norm_num
  by_cases h_1093:c=1093
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_1093_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99958 ≤ p:=by
        rw [edge_1093_length] at ht
        omega
      apply potential_step_from_cut (cut:=99958) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1093,bv_1093]
      norm_num
  by_cases h_1381:c=1381
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_1381_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:11047 ≤ p:=by
        rw [edge_1381_length] at ht
        omega
      apply potential_step_from_cut (cut:=11047) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1381,bv_1381]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_53,if_neg h_71,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_127,if_neg h_137,if_neg h_173,if_neg h_191,if_neg h_257,if_neg h_367,if_neg h_463,if_neg h_487,if_neg h_547,if_neg h_691,if_neg h_733,if_neg h_751,if_neg h_1093,if_neg h_1381]
end E11Forest.Case_seeded_missing_71
namespace E11Forest.Case_seeded_missing_71
open Finset
def mandatoryRoots:Finset ℕ:={5,11,23,47}
def optionalRoots:Finset ℕ:={191}
def rootExceptions:Finset ℕ:={5,11,23,47,53,71,191}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=2) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=4) (b:=1) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  have hpF:=(mem_sdiff.mp hp).1
  simp only [optionalRoots,mem_singleton] at hpF
  rcases hpF with rfl
  · norm_num [bv_191]
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · norm_num [bv_53]
  · norm_num [bv_71]
  · exact False.elim (hpF (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_127,bv_191,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_199_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_seeded_missing_71
namespace E11Forest.Case_seeded_missing_127
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,127,331,661]
def core:List ℕ:=[5,11,23,29,31,43,47,61,71]
def noSupplier:List ℕ:=[]
def spent:ℕ:=7
def tokens:ℕ:=0
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(53,(7,1,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=53 then 1 else
  if p=127 then 1 else
  if p=5 then (2391164943/1953125000:ℚ) else
  if p=11 then (4759869177/4296875000:ℚ) else
  if p=23 then (104078689/100000000:ℚ) else
  if p=29 then (25711451/25000000:ℚ) else
  if p=31 then (101861123/96875000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (15872/15625:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=71 then (12518379/12500000:ℚ) else
  if p=283 then (25088841/25000000:ℚ) else
  if p=463 then (20043873/20000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(2391164943/1953125000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(4759869177/4296875000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(104078689/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(25711451/25000000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(101861123/96875000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(15872/15625:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(12518379/12500000:ℚ):=by
  norm_num [beta]
theorem wv_71:wf rho 71=(1107072/1109375:ℚ):=by
  unfold wf rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_283:beta 283=(25088841/25000000:ℚ):=by
  norm_num [beta]
theorem wv_283:wf rho 283=(284/283:ℚ):=by
  unfold wf rho
  rw [hv_283]
  norm_num
theorem bv_463:beta 463=(20043873/20000000:ℚ):=by
  norm_num [beta]
theorem wv_463:wf rho 463=(464/463:ℚ):=by
  unfold wf rho
  rw [hv_463]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_53:p=53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_127:p=127
  · subst p
    exact False.elim (ctx.absent 127 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_71:p=71
  · subst p
    rw [wv_71,bv_71]
    unfold dp rho
    rw [hv_71]
    norm_num
  by_cases h_283:p=283
  · subst p
    rw [wv_283,bv_283]
    unfold dp rho
    rw [hv_283]
    norm_num
  by_cases h_463:p=463
  · subst p
    rw [wv_463,bv_463]
    unfold dp rho
    rw [hv_463]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_53,if_neg h_127,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_283,if_neg h_463,if_neg h_487]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(7,1,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(7,1,0),(1,3,0),(1,17,0),(7,1,0),(1,3,0),(0,463,0),
  (7,1,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [463] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [463] forbid core noSupplier tokens edge_29
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (7,1,0),(4,5,0),(1,3,0),(7,1,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(7,1,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(7,1,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(7,1,0),(1,3,0),(1,7,0),(7,1,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_71:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(0,283,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_71_length:edge_71.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [283] forbid core noSupplier tokens edge_71=true:=by
  apply allEdgeWitnesses_of_linear 71 [283] forbid core noSupplier tokens edge_71
  decide
def edge_283:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,31,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),
  (1,11,0),(4,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,13,0),(1,5,0),
  (1,3,0),(1,61,0),(4,19,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,17,0),
  (4,5,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (1,19,0),(1,7,0),(1,3,0),(1,5,0),(1,43,0),(1,3,0),(4,13,0),(4,5,0),
  (1,3,0),(1,11,0),(4,43,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,7,0),
  (4,7,0),(1,3,0),(1,5,0),(1,19,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),
  (4,19,0),(1,17,0),(1,3,0),(1,29,0),(1,5,0),(1,3,0),(1,181,0),(1,11,0),
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(7,1,0),
  (1,79,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,131,0),(1,61,0),(1,3,0),
  (1,5,0),(4,41,0),(1,3,0),(4,7,0),(4,5,0),(1,3,0),(1,41,0),(4,11,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,13,0),(1,83,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(1,137,0),(4,5,0),(1,3,0),(4,17,0),(1,97,0),(1,3,0),
  (1,67,0),(1,5,0),(1,3,0),(1,11,0),(1,17,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(1,113,0),(4,5,0),(1,3,0),(4,13,0),(1,7,0),(1,3,0),(1,23,0),
  (1,5,0),(1,3,0),(1,43,0),(4,31,0),(1,3,0),(1,5,0),(4,127,0),(1,3,0),
  (4,43,0),(1,11,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),(1,109,0),(1,5,0),
  (1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,149,0),
  (1,13,0),(1,3,0),(1,19,0),(1,211,0),(1,3,0),(1,73,0),(1,5,0),(1,3,0),
  (1,7,0),(1,101,0),(1,3,0),(1,5,0),(4,157,0),(1,3,0),(1,31,0),(1,7,0),
  (1,3,0),(7,1,0),(1,11,0),(1,3,0),(1,47,0),(1,5,0),(1,3,0),(4,7,0),
  (1,41,0),(1,3,0),(1,5,0),(1,67,0),(1,3,0),(1,7,0),(1,37,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_283_length:edge_283.length=176:=by rfl
set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [] forbid core noSupplier tokens edge_283=true:=by
  apply allEdgeWitnesses_of_linear 283 [] forbid core noSupplier tokens edge_283
  decide
def edge_463:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (1,13,0),(1,47,0),(1,3,0),(1,41,0),(4,13,0),(1,3,0),(1,17,0),(1,5,0),
  (1,3,0),(1,7,0),(1,73,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,71,0),
  (1,7,0),(1,3,0),(1,23,0),(1,11,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,19,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,13,0),
  (1,17,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),
  (1,47,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_463_length:edge_463.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [] forbid core noSupplier tokens edge_463=true:=by
  apply allEdgeWitnesses_of_linear 463 [] forbid core noSupplier tokens edge_463
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(7,1,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [] forbid core noSupplier tokens edge_487
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_53:c=53
  · subst c
    exact False.elim (ctx.absent 53 hc (by decide))
  by_cases h_127:c=127
  · subst c
    exact False.elim (ctx.absent 127 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    by_cases howner:p=43
    · subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · exact False.elim (ctx.noUsed p hp 43 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:367 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=367) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_29,bv_463,bv_29]
      norm_num
    · have hcut:913 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    by_cases howner:p=61
    · subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · exact False.elim (ctx.noUsed p hp 61 (by decide) 31
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:751 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=751) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_71:c=71
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_71_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_71,bv_283,bv_71]
      norm_num
    · have hcut:564 ≤ p:=by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut:=564) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71,bv_71]
      norm_num
  by_cases h_283:c=283
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99999 ≤ p:=by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut:=99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283,bv_283]
      norm_num
  by_cases h_463:c=463
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:59261 ≤ p:=by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut:=59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463,bv_463]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_53,if_neg h_127,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_283,if_neg h_463,if_neg h_487]
end E11Forest.Case_seeded_missing_127
namespace E11Forest.Case_seeded_missing_127
open Finset
def mandatoryRoots:Finset ℕ:={5,11,23,47,71}
def optionalRoots:Finset ℕ:=∅
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=2) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=4) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=2) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  simp [optionalRoots] at hp
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · norm_num [bv_53]
  · exact False.elim (hpG (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_seeded_missing_127
namespace E11Forest.Case_seeded_missing_283
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,283,331,661]
def core:List ℕ:=[5,11,23,29,31,43,47,61,71,127]
def noSupplier:List ℕ:=[]
def spent:ℕ:=7
def tokens:ℕ:=0
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(13,(3,7,0)),(19,(6,5,29)),(37,(3,19,0)),(53,(7,1,0)),(73,(3,37,0)),(79,(6,5,29)),(89,(6,5,29)),(101,(3,17,0)),(103,(3,13,0)),(107,(7,1,0)),(149,(5,5,0)),(157,(3,79,0)),(179,(6,5,29)),(211,(3,53,0)),(227,(7,1,0)),(239,(6,5,29)),(307,(3,7,0)),(337,(5,13,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=53 then 1 else
  if p=5 then (2391164943/1953125000:ℚ) else
  if p=11 then (4759869177/4296875000:ℚ) else
  if p=23 then (103938779/100000000:ℚ) else
  if p=29 then (25711451/25000000:ℚ) else
  if p=31 then (101861123/96875000:ℚ) else
  if p=43 then (51181389/50000000:ℚ) else
  if p=47 then (50739661/50000000:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=71 then (4989897/5000000:ℚ) else
  if p=127 then (50394709/50000000:ℚ) else
  if p=367 then (50205643/50000000:ℚ) else
  if p=463 then (20043873/20000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  if p=733 then (100138429/100000000:ℚ) else
  if p=751 then (100166501/100000000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(2391164943/1953125000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(4759869177/4296875000:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(103938779/100000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(25711451/25000000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(101861123/96875000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(51181389/50000000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(50739661/50000000:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(4989897/5000000:ℚ):=by
  norm_num [beta]
theorem wv_71:wf rho 71=(1107072/1109375:ℚ):=by
  unfold wf rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(50394709/50000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_367:beta 367=(50205643/50000000:ℚ):=by
  norm_num [beta]
theorem wv_367:wf rho 367=(368/367:ℚ):=by
  unfold wf rho
  rw [hv_367]
  norm_num
theorem bv_463:beta 463=(20043873/20000000:ℚ):=by
  norm_num [beta]
theorem wv_463:wf rho 463=(464/463:ℚ):=by
  unfold wf rho
  rw [hv_463]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_733:beta 733=(100138429/100000000:ℚ):=by
  norm_num [beta]
theorem wv_733:wf rho 733=(734/733:ℚ):=by
  unfold wf rho
  rw [hv_733]
  norm_num
theorem bv_751:beta 751=(100166501/100000000:ℚ):=by
  norm_num [beta]
theorem wv_751:wf rho 751=(752/751:ℚ):=by
  unfold wf rho
  rw [hv_751]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_53:p=53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_71:p=71
  · subst p
    rw [wv_71,bv_71]
    unfold dp rho
    rw [hv_71]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  by_cases h_367:p=367
  · subst p
    rw [wv_367,bv_367]
    unfold dp rho
    rw [hv_367]
    norm_num
  by_cases h_463:p=463
  · subst p
    rw [wv_463,bv_463]
    unfold dp rho
    rw [hv_463]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  by_cases h_733:p=733
  · subst p
    rw [wv_733,bv_733]
    unfold dp rho
    rw [hv_733]
    norm_num
  by_cases h_751:p=751
  · subst p
    rw [wv_751,bv_751]
    unfold dp rho
    rw [hv_751]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_53,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_367,if_neg h_463,if_neg h_487,if_neg h_733,if_neg h_751]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(7,1,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(0,367,0),
  (1,7,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=10:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [367] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [367] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(7,1,0),(1,3,0),(1,17,0),(7,1,0),(1,3,0),(0,463,0),
  (7,1,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [463] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [463] forbid core noSupplier tokens edge_29
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (7,1,0),(4,5,0),(1,3,0),(7,1,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(7,1,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(7,1,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(7,1,0),(1,3,0),(1,7,0),(7,1,0),(1,3,0),(0,751,0),
  (1,5,0),(1,3,0),(4,11,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=12:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [751] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [751] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_71:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(2,283,0),(1,5,0),(1,3,0),(4,5,0),(1,23,0),(1,3,0),(1,5,0),
  (7,1,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),(4,7,0),(4,5,0),(1,3,0),
  (1,19,0),(1,5,0),(1,3,0),(1,17,0),(1,11,0),(1,3,0),(1,5,0),(7,1,0),
  (1,3,0),(4,13,0),(7,1,0),(1,3,0),(1,23,0),(4,5,0),(1,3,0),(1,7,0),
  (1,5,0),(1,3,0),(4,5,0),(1,19,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),
  (4,41,0),(1,67,0),(1,3,0),(4,11,0),(4,5,0),(1,3,0),(4,47,0),(1,5,0),
  (1,3,0),(1,31,0),(1,13,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(4,7,0),
  (4,19,0),(1,3,0),(4,59,0),(1,7,0),(1,3,0),(4,31,0),(1,5,0),(1,3,0),
  (1,11,0),(4,11,0),(1,3,0),(1,5,0),(1,97,0),(1,3,0),(1,17,0),(7,1,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),(4,43,0),(1,11,0),(1,3,0),
  (3,89,0),(1,13,0),(1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,7,0),(1,43,0),
  (1,3,0),(1,5,0),(4,11,0),(1,3,0),(3,101,0),(1,7,0),(1,3,0),(4,13,0),
  (1,17,0),(1,3,0),(3,107,0),(1,5,0),(1,3,0),(4,5,0),(4,37,0),(1,3,0),
  (1,5,0),(4,19,0),(1,3,0),(1,7,0),(1,37,0),(1,3,0),(1,61,0),(1,11,0),
  (1,3,0),(1,17,0),(1,5,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(1,11,0),(4,11,0),(1,3,0),(1,53,0),(1,29,0),(1,3,0),
  (1,7,0),(1,5,0),(1,3,0),(1,103,0),(4,47,0),(1,3,0),(1,5,0),(1,7,0),
  (1,3,0),(3,73,0),(4,7,0),(1,3,0),(3,149,0),(1,19,0),(1,3,0),(1,113,0),
  (1,5,0),(1,3,0),(1,13,0),(1,17,0),(1,3,0),(1,5,0),(1,107,0),(1,3,0),
  (4,7,0),(7,1,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,23,0),(1,5,0),
  (1,3,0),(1,101,0),(4,19,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(1,67,0),
  (1,41,0),(1,3,0),(1,7,0),(1,61,0),(1,3,0),(1,43,0),(1,5,0),(1,3,0),
  (1,109,0),(1,7,0),(1,3,0),(1,5,0),(1,47,0),(1,3,0),(1,37,0),(1,137,0),
  (1,3,0),(1,13,0),(4,5,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,7,0),
  (4,67,0),(1,3,0),(1,5,0),(1,83,0),(1,3,0),(3,103,0),(1,7,0),(1,3,0),
  (1,59,0),(4,5,0),(1,3,0),(4,53,0),(1,5,0),(1,3,0),(4,5,0),(7,1,0),
  (1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(1,29,0),(1,3,0),(1,17,0),
  (1,43,0),(1,3,0),(3,227,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),(1,3,0),
  (1,5,0),(1,149,0),(1,3,0),(1,23,0),(1,73,0),(1,3,0),(3,239,0),(1,53,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,19,0),(1,13,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(1,29,0),(1,11,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_71_length:edge_71.length=253:=by rfl
set_option maxRecDepth 4096 in
theorem edge_71_checked :
    allEdgeWitnesses 71 [] forbid core noSupplier tokens edge_71=true:=by
  apply allEdgeWitnesses_of_linear 71 [] forbid core noSupplier tokens edge_71
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(7,1,0),(1,5,0),(1,3,0),(7,1,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(7,1,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(7,1,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(7,1,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0),(3,211,0),(1,3,0),(4,71,0),(1,5,0),(1,3,0),(1,83,0),
  (4,7,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(1,113,0),(1,13,0),(1,3,0),
  (4,5,0),(1,137,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,23,0),(1,11,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,61,0),(1,3,0),(1,47,0),
  (1,41,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(4,41,0),(1,43,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(4,7,0),(1,179,0),(1,3,0),(1,239,0),(1,7,0),
  (1,3,0),(1,19,0),(1,5,0),(1,3,0),(4,29,0),(1,13,0),(1,3,0),(1,5,0),
  (1,11,0),(1,3,0),(1,73,0),(4,67,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (4,7,0),(1,5,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,41,0),(3,283,0),(1,3,0),(1,191,0),(4,11,0),(1,3,0),(1,13,0),
  (1,5,0),(1,3,0),(1,7,0),(4,73,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (4,11,0),(1,7,0),(1,3,0),(1,23,0),(1,13,0),(1,3,0),(4,101,0),(1,5,0),
  (1,3,0),(4,17,0),(3,307,0),(1,3,0),(1,5,0),(1,71,0),(1,3,0),(1,7,0),
  (1,107,0),(1,3,0),(1,19,0),(4,79,0),(1,3,0),(1,37,0),(1,5,0),(1,3,0),
  (4,107,0),(1,17,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,13,0),(4,41,0),
  (1,3,0),(1,79,0),(1,11,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,31,0),
  (3,337,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,11,0),(4,7,0),(1,3,0),
  (4,5,0),(1,23,0),(1,3,0),(1,157,0),(1,5,0),(1,3,0),(4,13,0),(1,29,0),
  (1,3,0),(1,5,0),(1,37,0),(1,3,0),(4,7,0),(3,179,0),(1,3,0),(1,61,0),
  (1,7,0),(1,3,0),(1,137,0),(1,5,0),(1,3,0),(1,13,0),(1,31,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,17,0),(1,3,0),(1,7,0),(1,43,0),
  (1,3,0),(1,67,0),(1,5,0),(1,3,0),(1,29,0),(1,7,0),(1,3,0),(1,5,0),
  (4,5,0),(1,3,0),(4,43,0),(1,139,0),(1,3,0),(1,17,0),(1,19,0),(1,3,0),
  (1,173,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=393:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [] forbid core noSupplier tokens edge_127
  decide
def edge_367:List (ℕ × ℕ × ℕ):=[
  (0,733,0)
]
set_option maxRecDepth 4096 in
theorem edge_367_length:edge_367.length=1:=by rfl
set_option maxRecDepth 4096 in
theorem edge_367_checked :
    allEdgeWitnesses 367 [733] forbid core noSupplier tokens edge_367=true:=by
  apply allEdgeWitnesses_of_linear 367 [733] forbid core noSupplier tokens edge_367
  decide
def edge_463:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (1,13,0),(1,47,0),(1,3,0),(1,41,0),(4,13,0),(1,3,0),(1,17,0),(1,5,0),
  (1,3,0),(1,7,0),(1,73,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,71,0),
  (1,7,0),(1,3,0),(1,23,0),(1,11,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,19,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,13,0),
  (1,17,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),
  (1,47,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_463_length:edge_463.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [] forbid core noSupplier tokens edge_463=true:=by
  apply allEdgeWitnesses_of_linear 463 [] forbid core noSupplier tokens edge_463
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(7,1,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [] forbid core noSupplier tokens edge_487
  decide
def edge_733:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,11,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),
  (1,79,0),(1,107,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),(1,11,0),(1,5,0),
  (1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,151,0),
  (1,67,0),(1,3,0),(7,1,0),(4,7,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),
  (1,7,0),(4,17,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(4,13,0),(1,7,0),
  (1,3,0),(1,23,0),(1,13,0),(1,3,0),(1,41,0),(1,5,0),(1,3,0),(1,11,0),
  (1,29,0),(1,3,0),(1,5,0),(4,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),
  (4,19,0),(4,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(4,7,0),(1,17,0),
  (1,3,0),(1,5,0),(4,67,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_733_length:edge_733.length=68:=by rfl
set_option maxRecDepth 4096 in
theorem edge_733_checked :
    allEdgeWitnesses 733 [] forbid core noSupplier tokens edge_733=true:=by
  apply allEdgeWitnesses_of_linear 733 [] forbid core noSupplier tokens edge_733
  decide
def edge_751:List (ℕ × ℕ × ℕ):=[
  (1,19,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_751_length:edge_751.length=3:=by rfl
set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [] forbid core noSupplier tokens edge_751=true:=by
  apply allEdgeWitnesses_of_linear 751 [] forbid core noSupplier tokens edge_751
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_53:c=53
  · subst c
    exact False.elim (ctx.absent 53 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    by_cases howner:p=43
    · subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · exact False.elim (ctx.noUsed p hp 43 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_23,bv_367,bv_23]
      norm_num
    · have hcut:488 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=488) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_29,bv_463,bv_29]
      norm_num
    · have hcut:913 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    by_cases howner:p=61
    · subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · exact False.elim (ctx.noUsed p hp 61 (by decide) 31
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:5503 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=5503) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_47,bv_751,bv_47]
      norm_num
    · have hcut:1203 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=1203) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_71:c=71
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_71_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:36064 ≤ p:=by
        rw [edge_71_length] at ht
        omega
      apply potential_step_from_cut (cut:=36064) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_71,bv_71]
      norm_num
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99968 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  by_cases h_367:c=367
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_367_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_367,bv_733,bv_367]
      norm_num
    · have hcut:1446 ≤ p:=by
        rw [edge_367_length] at ht
        omega
      apply potential_step_from_cut (cut:=1446) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_367,bv_367]
      norm_num
  by_cases h_463:c=463
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:59261 ≤ p:=by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut:=59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463,bv_463]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  by_cases h_733:c=733
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_733_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99970 ≤ p:=by
        rw [edge_733_length] at ht
        omega
      apply potential_step_from_cut (cut:=99970) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_733,bv_733]
      norm_num
  by_cases h_751:c=751
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:6007 ≤ p:=by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut:=6007) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751,bv_751]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_53,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_367,if_neg h_463,if_neg h_487,if_neg h_733,if_neg h_751]
end E11Forest.Case_seeded_missing_283
namespace E11Forest.Case_seeded_missing_283
open Finset
def mandatoryRoots:Finset ℕ:={5,11,23,47,71}
def optionalRoots:Finset ℕ:=∅
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=2) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=4) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=2) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  simp [optionalRoots] at hp
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · norm_num [bv_53]
  · exact False.elim (hpG (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_seeded_missing_283
namespace E11Forest.Case_seeded_missing_367
open Finset
def seedForbid:List ℕ:=[2,3,7,17,67,83,331,367,661]
def core:List ℕ:=[5,11,23,29,31,43,47,61,71,127,283]
def noSupplier:List ℕ:=[]
def spent:ℕ:=7
def tokens:ℕ:=0
def dag:List (ℕ × (ℕ × ℕ × ℕ)):=[(19,(6,5,29)),(37,(3,19,0)),(53,(7,1,0)),(59,(6,5,29)),(73,(3,37,0)),(79,(6,5,29)),(157,(3,79,0)),(211,(3,53,0))]
def forbid:List ℕ:=absenceDAGForbid seedForbid dag
theorem extend_context {R:Finset ℕ}
    (ctx:CaseContext R seedForbid core noSupplier tokens) :
    CaseContext R forbid core noSupplier tokens:=by
  exact absence_dag_sound (dag:=dag) ctx (by decide)
def rho:ℚ:=(124/125:ℚ)
theorem rho_pos:0 < rho:=by norm_num [rho]
theorem rho_le_one:rho ≤ 1:=by norm_num [rho]
def beta (p:ℕ):ℚ :=
  if p=53 then 1 else
  if p=5 then (2391164943/1953125000:ℚ) else
  if p=11 then (594887427/537109375:ℚ) else
  if p=23 then (51792743/50000000:ℚ) else
  if p=29 then (25711451/25000000:ℚ) else
  if p=31 then (101861123/96875000:ℚ) else
  if p=43 then (6396639/6250000:ℚ) else
  if p=47 then (50732229/50000000:ℚ) else
  if p=61 then (101861123/100000000:ℚ) else
  if p=71 then (433986771618/433349609375:ℚ) else
  if p=127 then (50395103/50000000:ℚ) else
  if p=283 then (25088841/25000000:ℚ) else
  if p=463 then (20043873/20000000:ℚ) else
  if p=487 then (100218201/100000000:ℚ) else
  if p=751 then (100151829/100000000:ℚ) else
  if p=1471 then (100069983/100000000:ℚ) else
  if p=2161 then (100049169/100000000:ℚ) else
  if p=5503 then (100020173/100000000:ℚ) else
  if p=6007 then (12502331/12500000:ℚ) else
  dp rho p
theorem bv_5:beta 5=(2391164943/1953125000:ℚ):=by
  norm_num [beta]
theorem wv_5:wf rho 5=(744/625:ℚ):=by
  unfold wf rho
  rw [hv_5]
  norm_num
theorem bv_11:beta 11=(594887427/537109375:ℚ):=by
  norm_num [beta]
theorem wv_11:wf rho 11=(1488/1375:ℚ):=by
  unfold wf rho
  rw [hv_11]
  norm_num
theorem bv_23:beta 23=(51792743/50000000:ℚ):=by
  norm_num [beta]
theorem wv_23:wf rho 23=(2976/2875:ℚ):=by
  unfold wf rho
  rw [hv_23]
  norm_num
theorem bv_29:beta 29=(25711451/25000000:ℚ):=by
  norm_num [beta]
theorem wv_29:wf rho 29=(744/725:ℚ):=by
  unfold wf rho
  rw [hv_29]
  norm_num
theorem bv_31:beta 31=(101861123/96875000:ℚ):=by
  norm_num [beta]
theorem wv_31:wf rho 31=(32/31:ℚ):=by
  unfold wf rho
  rw [hv_31]
  norm_num
theorem bv_43:beta 43=(6396639/6250000:ℚ):=by
  norm_num [beta]
theorem wv_43:wf rho 43=(44/43:ℚ):=by
  unfold wf rho
  rw [hv_43]
  norm_num
theorem bv_47:beta 47=(50732229/50000000:ℚ):=by
  norm_num [beta]
theorem wv_47:wf rho 47=(5952/5875:ℚ):=by
  unfold wf rho
  rw [hv_47]
  norm_num
theorem bv_53:beta 53=(1/1:ℚ):=by
  norm_num [beta]
theorem bv_61:beta 61=(101861123/100000000:ℚ):=by
  norm_num [beta]
theorem wv_61:wf rho 61=(62/61:ℚ):=by
  unfold wf rho
  rw [hv_61]
  norm_num
theorem bv_71:beta 71=(433986771618/433349609375:ℚ):=by
  norm_num [beta]
theorem wv_71:wf rho 71=(1107072/1109375:ℚ):=by
  unfold wf rho
  rw [hv_71]
  norm_num
theorem bv_127:beta 127=(50395103/50000000:ℚ):=by
  norm_num [beta]
theorem wv_127:wf rho 127=(128/127:ℚ):=by
  unfold wf rho
  rw [hv_127]
  norm_num
theorem bv_283:beta 283=(25088841/25000000:ℚ):=by
  norm_num [beta]
theorem wv_283:wf rho 283=(284/283:ℚ):=by
  unfold wf rho
  rw [hv_283]
  norm_num
theorem bv_463:beta 463=(20043873/20000000:ℚ):=by
  norm_num [beta]
theorem wv_463:wf rho 463=(464/463:ℚ):=by
  unfold wf rho
  rw [hv_463]
  norm_num
theorem bv_487:beta 487=(100218201/100000000:ℚ):=by
  norm_num [beta]
theorem wv_487:wf rho 487=(488/487:ℚ):=by
  unfold wf rho
  rw [hv_487]
  norm_num
theorem bv_751:beta 751=(100151829/100000000:ℚ):=by
  norm_num [beta]
theorem wv_751:wf rho 751=(752/751:ℚ):=by
  unfold wf rho
  rw [hv_751]
  norm_num
theorem bv_1471:beta 1471=(100069983/100000000:ℚ):=by
  norm_num [beta]
theorem wv_1471:wf rho 1471=(1472/1471:ℚ):=by
  unfold wf rho
  rw [hv_1471]
  norm_num
theorem bv_2161:beta 2161=(100049169/100000000:ℚ):=by
  norm_num [beta]
theorem wv_2161:wf rho 2161=(2162/2161:ℚ):=by
  unfold wf rho
  rw [hv_2161]
  norm_num
theorem bv_5503:beta 5503=(100020173/100000000:ℚ):=by
  norm_num [beta]
theorem wv_5503:wf rho 5503=(5504/5503:ℚ):=by
  unfold wf rho
  rw [hv_5503]
  norm_num
theorem bv_6007:beta 6007=(12502331/12500000:ℚ):=by
  norm_num [beta]
theorem wv_6007:wf rho 6007=(6008/6007:ℚ):=by
  unfold wf rho
  rw [hv_6007]
  norm_num
theorem bv_8191:beta 8191=(4096/4095:ℚ):=by
  change dp rho 8191=(4096/4095:ℚ)
  unfold dp rho
  rw [hv_8191]
  norm_num
theorem bounds {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,wf rho p ≤ beta p ∧
      beta p ≤ dp rho p:=by
  intro p hp
  by_cases h_53:p=53
  · subst p
    exact False.elim (ctx.absent 53 hp (by decide))
  by_cases h_5:p=5
  · subst p
    rw [wv_5,bv_5]
    unfold dp rho
    rw [hv_5]
    norm_num
  by_cases h_11:p=11
  · subst p
    rw [wv_11,bv_11]
    unfold dp rho
    rw [hv_11]
    norm_num
  by_cases h_23:p=23
  · subst p
    rw [wv_23,bv_23]
    unfold dp rho
    rw [hv_23]
    norm_num
  by_cases h_29:p=29
  · subst p
    rw [wv_29,bv_29]
    unfold dp rho
    rw [hv_29]
    norm_num
  by_cases h_31:p=31
  · subst p
    rw [wv_31,bv_31]
    unfold dp rho
    rw [hv_31]
    norm_num
  by_cases h_43:p=43
  · subst p
    rw [wv_43,bv_43]
    unfold dp rho
    rw [hv_43]
    norm_num
  by_cases h_47:p=47
  · subst p
    rw [wv_47,bv_47]
    unfold dp rho
    rw [hv_47]
    norm_num
  by_cases h_61:p=61
  · subst p
    rw [wv_61,bv_61]
    unfold dp rho
    rw [hv_61]
    norm_num
  by_cases h_71:p=71
  · subst p
    rw [wv_71,bv_71]
    unfold dp rho
    rw [hv_71]
    norm_num
  by_cases h_127:p=127
  · subst p
    rw [wv_127,bv_127]
    unfold dp rho
    rw [hv_127]
    norm_num
  by_cases h_283:p=283
  · subst p
    rw [wv_283,bv_283]
    unfold dp rho
    rw [hv_283]
    norm_num
  by_cases h_463:p=463
  · subst p
    rw [wv_463,bv_463]
    unfold dp rho
    rw [hv_463]
    norm_num
  by_cases h_487:p=487
  · subst p
    rw [wv_487,bv_487]
    unfold dp rho
    rw [hv_487]
    norm_num
  by_cases h_751:p=751
  · subst p
    rw [wv_751,bv_751]
    unfold dp rho
    rw [hv_751]
    norm_num
  by_cases h_1471:p=1471
  · subst p
    rw [wv_1471,bv_1471]
    unfold dp rho
    rw [hv_1471]
    norm_num
  by_cases h_2161:p=2161
  · subst p
    rw [wv_2161,bv_2161]
    unfold dp rho
    rw [hv_2161]
    norm_num
  by_cases h_5503:p=5503
  · subst p
    rw [wv_5503,bv_5503]
    unfold dp rho
    rw [hv_5503]
    norm_num
  by_cases h_6007:p=6007
  · subst p
    rw [wv_6007,bv_6007]
    unfold dp rho
    rw [hv_6007]
    norm_num
  have hdefault:beta p=dp rho p:=by
    simp only [beta,if_neg h_53,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_283,if_neg h_463,if_neg h_487,if_neg h_751,if_neg h_1471,if_neg h_2161,if_neg h_5503,if_neg h_6007]
  rw [hdefault]
  exact ⟨weight_le_default rho_pos (ctx.primes p hp).1.two_le,le_rfl⟩
def edge_23:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,7,0),(7,1,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(2,367,0),
  (1,7,0),(1,3,0),(1,5,0),(1,19,0),(1,3,0),(4,7,0),(1,13,0),(1,3,0),
  (1,11,0),(7,1,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,7,0),(7,1,0),
  (1,3,0),(1,5,0),(1,17,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),(0,1471,0),
  (1,37,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(4,19,0),(1,11,0),(1,3,0),
  (1,5,0),(4,7,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(0,2161,0),(7,1,0),
  (1,3,0),(1,11,0),(1,5,0),(1,3,0),(3,53,0),(1,13,0),(1,3,0),(1,5,0),
  (4,19,0),(1,3,0),(3,59,0),(1,31,0),(1,3,0),(6,31,61)
]
set_option maxRecDepth 4096 in
theorem edge_23_length:edge_23.length=62:=by rfl
set_option maxRecDepth 4096 in
theorem edge_23_checked :
    allEdgeWitnesses 23 [1471,2161] forbid core noSupplier tokens edge_23=true:=by
  apply allEdgeWitnesses_of_linear 23 [1471,2161] forbid core noSupplier tokens edge_23
  decide
def edge_29:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,5,0),(7,1,0),(1,3,0),(1,17,0),(7,1,0),(1,3,0),(0,463,0),
  (7,1,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_29_length:edge_29.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_29_checked :
    allEdgeWitnesses 29 [463] forbid core noSupplier tokens edge_29=true:=by
  apply allEdgeWitnesses_of_linear 29 [463] forbid core noSupplier tokens edge_29
  decide
def edge_43:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (7,1,0),(4,5,0),(1,3,0),(7,1,0),(4,13,0),(1,3,0),(4,5,0),(1,5,0),
  (1,3,0),(1,7,0),(1,23,0),(1,3,0),(1,5,0),(1,31,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(1,11,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,37,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(1,19,0),
  (1,3,0),(1,23,0),(5,43,0),(1,3,0),(1,53,0),(1,5,0),(1,3,0),(7,1,0),
  (1,11,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(7,1,0),(4,5,0),(1,3,0),
  (1,13,0),(4,29,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(0,5503,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,13,0),(1,3,0),(1,41,0),
  (3,73,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,19,0),(3,79,0),(1,3,0),
  (1,5,0),(1,11,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),(4,29,0),(1,7,0),
  (1,3,0),(1,71,0),(1,5,0),(1,3,0),(1,11,0),(1,59,0),(1,3,0),(1,5,0),
  (1,19,0),(1,3,0),(4,11,0),(4,5,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (4,5,0),(1,5,0),(1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(4,19,0),(1,11,0)
]
set_option maxRecDepth 4096 in
theorem edge_43_length:edge_43.length=115:=by rfl
set_option maxRecDepth 4096 in
theorem edge_43_checked :
    allEdgeWitnesses 43 [5503] forbid core noSupplier tokens edge_43=true:=by
  apply allEdgeWitnesses_of_linear 43 [5503] forbid core noSupplier tokens edge_43
  decide
def edge_47:List (ℕ × ℕ × ℕ):=[
  (1,3,0),(1,11,0),(7,1,0),(1,3,0),(1,7,0),(7,1,0),(1,3,0),(0,751,0),
  (1,5,0),(1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_47_length:edge_47.length=14:=by rfl
set_option maxRecDepth 4096 in
theorem edge_47_checked :
    allEdgeWitnesses 47 [751] forbid core noSupplier tokens edge_47=true:=by
  apply allEdgeWitnesses_of_linear 47 [751] forbid core noSupplier tokens edge_47
  decide
def edge_61:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(1,5,0),(0,487,0),(1,3,0),(1,17,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_61_length:edge_61.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_61_checked :
    allEdgeWitnesses 61 [487] forbid core noSupplier tokens edge_61=true:=by
  apply allEdgeWitnesses_of_linear 61 [487] forbid core noSupplier tokens edge_61
  decide
def edge_127:List (ℕ × ℕ × ℕ):=[
  (1,11,0),(1,3,0),(7,1,0),(1,5,0),(1,3,0),(7,1,0),(4,7,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,11,0),(4,13,0),(1,3,0),(1,13,0),(1,17,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(1,37,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(7,1,0),(1,13,0),(1,3,0),(1,19,0),(4,31,0),(1,3,0),
  (1,17,0),(1,5,0),(1,3,0),(1,41,0),(4,37,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(4,7,0),(1,67,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,73,0),
  (1,5,0),(1,3,0),(4,17,0),(1,47,0),(1,3,0),(1,5,0),(1,61,0),(1,3,0),
  (1,31,0),(4,29,0),(1,3,0),(1,7,0),(4,61,0),(1,3,0),(4,7,0),(1,5,0),
  (1,3,0),(4,11,0),(1,7,0),(1,3,0),(1,5,0),(1,23,0),(1,3,0),(7,1,0),
  (4,73,0),(1,3,0),(1,43,0),(1,97,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),
  (1,7,0),(1,59,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,19,0),(1,7,0),
  (1,3,0),(4,5,0),(1,29,0),(1,3,0),(1,13,0),(1,5,0),(1,3,0),(1,37,0),
  (1,71,0),(1,3,0),(1,5,0),(1,11,0),(1,3,0),(1,7,0),(4,103,0),(1,3,0),
  (4,5,0),(1,13,0),(1,3,0),(7,1,0),(1,5,0),(1,3,0),(1,11,0),(4,7,0),
  (1,3,0),(1,5,0),(4,5,0),(1,3,0),(4,13,0),(1,17,0),(1,3,0),(1,29,0),
  (1,73,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0),(5,127,0),(1,3,0),
  (1,5,0),(1,7,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,17,0),(4,17,0),
  (1,3,0),(4,23,0),(1,5,0),(1,3,0),(1,59,0),(4,71,0),(1,3,0),(1,5,0),
  (1,13,0),(1,3,0),(4,7,0),(4,37,0),(1,3,0),(1,31,0),(1,7,0),(1,3,0),
  (4,17,0),(1,5,0),(1,3,0),(4,13,0),(3,157,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,23,0),(1,19,0),(1,3,0),(1,7,0),(1,11,0),(1,3,0),(1,71,0),
  (1,5,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),
  (1,11,0),(1,29,0),(1,3,0),(1,131,0),(1,31,0),(1,3,0),(1,53,0),(1,5,0),
  (1,3,0),(1,7,0),(4,11,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(4,5,0),(4,7,0),(1,3,0),(4,11,0),(1,5,0),(1,3,0),
  (1,19,0),(4,101,0),(1,3,0),(1,5,0),(4,5,0),(1,3,0),(1,7,0),(1,23,0),
  (1,3,0),(1,11,0),(3,211,0),(1,3,0),(4,71,0),(1,5,0),(1,3,0),(1,83,0),
  (4,7,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),(1,113,0),(1,13,0),(1,3,0),
  (4,5,0),(1,137,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,23,0),(1,11,0),
  (1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,17,0),(1,61,0),(1,3,0),(1,47,0),
  (1,41,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(4,41,0),(1,43,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(4,7,0),(1,179,0),(1,3,0),(1,239,0),(1,7,0),
  (1,3,0),(1,19,0),(1,5,0),(1,3,0),(4,29,0),(1,13,0),(1,3,0),(1,5,0),
  (1,11,0),(1,3,0),(1,73,0),(4,67,0),(1,3,0),(1,7,0),(1,17,0),(1,3,0),
  (4,7,0),(1,5,0),(1,3,0),(1,11,0),(1,7,0),(1,3,0),(1,5,0),(4,5,0),
  (1,3,0),(1,41,0)
]
set_option maxRecDepth 4096 in
theorem edge_127_length:edge_127.length=282:=by rfl
set_option maxRecDepth 4096 in
theorem edge_127_checked :
    allEdgeWitnesses 127 [] forbid core noSupplier tokens edge_127=true:=by
  apply allEdgeWitnesses_of_linear 127 [] forbid core noSupplier tokens edge_127
  decide
def edge_283:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,31,0),(1,3,0),(1,5,0),(1,17,0),(1,3,0),
  (1,11,0),(4,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,13,0),(1,5,0),
  (1,3,0),(1,61,0),(4,19,0),(1,3,0),(1,5,0),(4,11,0),(1,3,0),(1,17,0),
  (4,5,0),(1,3,0),(1,7,0),(1,13,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (1,19,0),(1,7,0),(1,3,0),(1,5,0),(1,43,0),(1,3,0),(4,13,0),(4,5,0),
  (1,3,0),(1,11,0),(4,43,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,7,0),
  (4,7,0),(1,3,0),(1,5,0),(1,19,0),(1,3,0),(1,13,0),(1,7,0),(1,3,0),
  (4,19,0),(1,17,0),(1,3,0),(1,29,0),(1,5,0),(1,3,0),(1,181,0),(1,11,0),
  (1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,7,0),(4,5,0),(1,3,0),(7,1,0),
  (1,79,0),(1,3,0),(1,11,0),(1,5,0),(1,3,0),(1,131,0),(1,61,0),(1,3,0),
  (1,5,0),(4,41,0),(1,3,0),(4,7,0),(4,5,0),(1,3,0),(1,41,0),(4,11,0),
  (1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,13,0),(1,83,0),(1,3,0),(1,5,0),
  (1,7,0),(1,3,0),(1,137,0),(4,5,0),(1,3,0),(4,17,0),(1,97,0),(1,3,0),
  (1,67,0),(1,5,0),(1,3,0),(1,11,0),(1,17,0),(1,3,0),(1,5,0),(4,7,0),
  (1,3,0),(1,113,0),(4,5,0),(1,3,0),(4,13,0),(1,7,0),(1,3,0),(1,23,0),
  (1,5,0),(1,3,0),(1,43,0),(4,31,0),(1,3,0),(1,5,0),(4,127,0),(1,3,0),
  (4,43,0),(1,11,0),(1,3,0),(1,7,0),(4,7,0),(1,3,0),(1,109,0),(1,5,0),
  (1,3,0),(1,37,0),(1,7,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,149,0),
  (1,13,0),(1,3,0),(1,19,0),(1,211,0),(1,3,0),(1,73,0),(1,5,0),(1,3,0),
  (1,7,0),(1,101,0),(1,3,0),(1,5,0),(4,157,0),(1,3,0),(1,31,0),(1,7,0),
  (1,3,0),(7,1,0),(1,11,0),(1,3,0),(1,47,0),(1,5,0),(1,3,0),(4,7,0),
  (1,41,0),(1,3,0),(1,5,0),(1,67,0),(1,3,0),(1,7,0),(1,37,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_283_length:edge_283.length=176:=by rfl
set_option maxRecDepth 4096 in
theorem edge_283_checked :
    allEdgeWitnesses 283 [] forbid core noSupplier tokens edge_283=true:=by
  apply allEdgeWitnesses_of_linear 283 [] forbid core noSupplier tokens edge_283
  decide
def edge_463:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(7,1,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (1,13,0),(1,47,0),(1,3,0),(1,41,0),(4,13,0),(1,3,0),(1,17,0),(1,5,0),
  (1,3,0),(1,7,0),(1,73,0),(1,3,0),(1,5,0),(1,13,0),(1,3,0),(1,71,0),
  (1,7,0),(1,3,0),(1,23,0),(1,11,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),
  (4,11,0),(1,19,0),(1,3,0),(1,5,0),(4,37,0),(1,3,0),(1,7,0),(4,5,0),
  (1,3,0),(4,7,0),(1,29,0),(1,3,0),(4,5,0),(1,5,0),(1,3,0),(1,13,0),
  (1,17,0),(1,3,0),(1,5,0),(1,179,0),(1,3,0),(1,31,0),(4,5,0),(1,3,0),
  (1,47,0),(1,43,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_463_length:edge_463.length=63:=by rfl
set_option maxRecDepth 4096 in
theorem edge_463_checked :
    allEdgeWitnesses 463 [] forbid core noSupplier tokens edge_463=true:=by
  apply allEdgeWitnesses_of_linear 463 [] forbid core noSupplier tokens edge_463
  decide
def edge_487:List (ℕ × ℕ × ℕ):=[
  (1,7,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(7,1,0),(1,17,0),(1,3,0),
  (1,5,0),(4,5,0),(1,3,0),(1,13,0),(1,11,0),(1,3,0),(1,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_487_length:edge_487.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_487_checked :
    allEdgeWitnesses 487 [] forbid core noSupplier tokens edge_487=true:=by
  apply allEdgeWitnesses_of_linear 487 [] forbid core noSupplier tokens edge_487
  decide
def edge_751:List (ℕ × ℕ × ℕ):=[
  (1,19,0),(1,3,0),(1,5,0),(0,6007,0),(1,3,0),(7,1,0),(4,7,0)
]
set_option maxRecDepth 4096 in
theorem edge_751_length:edge_751.length=7:=by rfl
set_option maxRecDepth 4096 in
theorem edge_751_checked :
    allEdgeWitnesses 751 [6007] forbid core noSupplier tokens edge_751=true:=by
  apply allEdgeWitnesses_of_linear 751 [6007] forbid core noSupplier tokens edge_751
  decide
def edge_1471:List (ℕ × ℕ × ℕ):=[
  (1,17,0),(1,3,0),(1,5,0),(1,7,0),(1,3,0),(1,19,0),(4,7,0),(1,3,0),
  (1,11,0),(1,13,0),(1,3,0),(1,43,0),(1,5,0),(1,3,0),(4,5,0),(1,103,0),
  (1,3,0),(1,5,0),(4,19,0),(1,3,0),(4,7,0),(1,59,0),(1,3,0),(7,1,0),
  (1,7,0),(1,3,0),(7,1,0),(1,5,0),(1,3,0),(4,5,0),(1,11,0),(1,3,0),
  (1,5,0)
]
set_option maxRecDepth 4096 in
theorem edge_1471_length:edge_1471.length=33:=by rfl
set_option maxRecDepth 4096 in
theorem edge_1471_checked :
    allEdgeWitnesses 1471 [] forbid core noSupplier tokens edge_1471=true:=by
  apply allEdgeWitnesses_of_linear 1471 [] forbid core noSupplier tokens edge_1471
  decide
def edge_2161:List (ℕ × ℕ × ℕ):=[
  (1,29,0),(1,3,0),(1,5,0),(1,59,0),(1,3,0),(7,1,0),(4,7,0),(1,3,0),
  (1,97,0),(1,11,0),(1,3,0),(1,7,0),(1,5,0),(1,3,0),(1,241,0)
]
set_option maxRecDepth 4096 in
theorem edge_2161_length:edge_2161.length=15:=by rfl
set_option maxRecDepth 4096 in
theorem edge_2161_checked :
    allEdgeWitnesses 2161 [] forbid core noSupplier tokens edge_2161=true:=by
  apply allEdgeWitnesses_of_linear 2161 [] forbid core noSupplier tokens edge_2161
  decide
def edge_5503:List (ℕ × ℕ × ℕ):=[
  (1,5,0),(1,3,0),(1,137,0),(1,7,0),(1,3,0),(1,5,0),(4,7,0),(1,3,0),
  (7,1,0)
]
set_option maxRecDepth 4096 in
theorem edge_5503_length:edge_5503.length=9:=by rfl
set_option maxRecDepth 4096 in
theorem edge_5503_checked :
    allEdgeWitnesses 5503 [] forbid core noSupplier tokens edge_5503=true:=by
  apply allEdgeWitnesses_of_linear 5503 [] forbid core noSupplier tokens edge_5503
  decide
def edge_6007:List (ℕ × ℕ × ℕ):=[
  (1,41,0),(1,3,0),(1,23,0),(1,5,0),(1,3,0),(1,11,0),(1,13,0),(1,3,0)
]
set_option maxRecDepth 4096 in
theorem edge_6007_length:edge_6007.length=8:=by rfl
set_option maxRecDepth 4096 in
theorem edge_6007_checked :
    allEdgeWitnesses 6007 [] forbid core noSupplier tokens edge_6007=true:=by
  apply allEdgeWitnesses_of_linear 6007 [] forbid core noSupplier tokens edge_6007
  decide
theorem step {R:Finset ℕ}
    (ctx:CaseContext R forbid core noSupplier tokens) :
    ∀ p ∈ R,∀ c ∈ R,c ∣ p+1 →
      (∀ q:ℕ,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ p+1 → c ≤ q) →
      wf rho c*beta p ≤ beta c:=by
  intro p hp c hc hdiv hleast
  by_cases h_53:c=53
  · subst c
    exact False.elim (ctx.absent 53 hc (by decide))
  by_cases h_5:c=5
  · subst c
    by_cases howner:p=29
    · subst p
      rw [wv_5,bv_29,bv_5]
      norm_num
    · exact False.elim (ctx.noUsed p hp 29 (by decide) 5
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_11:c=11
  · subst c
    by_cases howner:p=43
    · subst p
      rw [wv_11,bv_43,bv_11]
      norm_num
    · exact False.elim (ctx.noUsed p hp 43 (by decide) 11
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_23:c=23
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_23_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl
      · rw [wv_23,bv_1471,bv_23]
        norm_num
      · rw [wv_23,bv_2161,bv_23]
        norm_num
    · have hcut:2859 ≤ p:=by
        rw [edge_23_length] at ht
        omega
      apply potential_step_from_cut (cut:=2859) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_23,bv_23]
      norm_num
  by_cases h_29:c=29
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_29_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_29,bv_463,bv_29]
      norm_num
    · have hcut:913 ≤ p:=by
        rw [edge_29_length] at ht
        omega
      apply potential_step_from_cut (cut:=913) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_29,bv_29]
      norm_num
  by_cases h_31:c=31
  · subst c
    by_cases howner:p=61
    · subst p
      rw [wv_31,bv_61,bv_31]
      norm_num
    · exact False.elim (ctx.noUsed p hp 61 (by decide) 31
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_43:c=43
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_43_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_43,bv_5503,bv_43]
      norm_num
    · have hcut:9916 ≤ p:=by
        rw [edge_43_length] at ht
        omega
      apply potential_step_from_cut (cut:=9916) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_43,bv_43]
      norm_num
  by_cases h_47:c=47
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_47_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_47,bv_751,bv_47]
      norm_num
    · have hcut:1319 ≤ p:=by
        rw [edge_47_length] at ht
        omega
      apply potential_step_from_cut (cut:=1319) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_47,bv_47]
      norm_num
  by_cases h_61:c=61
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_61_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_61,bv_487,bv_61]
      norm_num
    · have hcut:918 ≤ p:=by
        rw [edge_61_length] at ht
        omega
      apply potential_step_from_cut (cut:=918) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_61,bv_61]
      norm_num
  by_cases h_71:c=71
  · subst c
    by_cases howner:p=283
    · subst p
      rw [wv_71,bv_283,bv_71]
      norm_num
    · exact False.elim (ctx.noUsed p hp 283 (by decide) 71
        (by norm_num) (by decide) (by decide) (by decide) howner hdiv)
  by_cases h_127:c=127
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_127_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:71879 ≤ p:=by
        rw [edge_127_length] at ht
        omega
      apply potential_step_from_cut (cut:=71879) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_127,bv_127]
      norm_num
  by_cases h_283:c=283
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_283_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99999 ≤ p:=by
        rw [edge_283_length] at ht
        omega
      apply potential_step_from_cut (cut:=99999) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_283,bv_283]
      norm_num
  by_cases h_463:c=463
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_463_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:59261 ≤ p:=by
        rw [edge_463_length] at ht
        omega
      apply potential_step_from_cut (cut:=59261) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_463,bv_463]
      norm_num
  by_cases h_487:c=487
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_487_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:15583 ≤ p:=by
        rw [edge_487_length] at ht
        omega
      apply potential_step_from_cut (cut:=15583) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_487,bv_487]
      norm_num
  by_cases h_751:c=751
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_751_checked hp hdiv
      (by norm_num) (by decide) hleast
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      subst p
      rw [wv_751,bv_6007,bv_751]
      norm_num
    · have hcut:10726 ≤ p:=by
        rw [edge_751_length] at ht
        omega
      apply potential_step_from_cut (cut:=10726) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_751,bv_751]
      norm_num
  by_cases h_1471:c=1471
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_1471_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99968 ≤ p:=by
        rw [edge_1471_length] at ht
        omega
      apply potential_step_from_cut (cut:=99968) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_1471,bv_1471]
      norm_num
  by_cases h_2161:c=2161
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_2161_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:69139 ≤ p:=by
        rw [edge_2161_length] at ht
        omega
      apply potential_step_from_cut (cut:=69139) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_2161,bv_2161]
      norm_num
  by_cases h_5503:c=5503
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_5503_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99965 ≤ p:=by
        rw [edge_5503_length] at ht
        omega
      apply potential_step_from_cut (cut:=99965) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_5503,bv_5503]
      norm_num
  by_cases h_6007:c=6007
  · subst c
    obtain ha | ht:=child_cases_of_witnesses ctx edge_6007_checked hp hdiv
      (by norm_num) (by decide) hleast
    · exact False.elim (List.not_mem_nil ha)
    · have hcut:99980 ≤ p:=by
        rw [edge_6007_length] at ht
        omega
      apply potential_step_from_cut (cut:=99980) rho_pos rho_le_one
        (ctx.primes p hp).1.two_le (by decide) hcut (bounds ctx p hp).2
      rw [wv_6007,bv_6007]
      norm_num
  apply potential_step_default rho_pos rho_le_one (ctx.primes c hc).1
    (ctx.primes c hc).2 (ctx.primes p hp).1 (ctx.primes p hp).2
    hdiv (bounds ctx p hp).2
  simp only [beta,if_neg h_53,if_neg h_5,if_neg h_11,if_neg h_23,if_neg h_29,if_neg h_31,if_neg h_43,if_neg h_47,if_neg h_61,if_neg h_71,if_neg h_127,if_neg h_283,if_neg h_463,if_neg h_487,if_neg h_751,if_neg h_1471,if_neg h_2161,if_neg h_5503,if_neg h_6007]
end E11Forest.Case_seeded_missing_367
namespace E11Forest.Case_seeded_missing_367
open Finset
def mandatoryRoots:Finset ℕ:={5,11,23,47,71}
def optionalRoots:Finset ℕ:=∅
def rootExceptions:Finset ℕ:={5,11,23,47,53,71}
theorem optional_roots_diff:optionalRoots \ mandatoryRoots=optionalRoots:=by decide
theorem core_budget_spent:3^spent ∣ ∏ q ∈ core.toFinset,(q+1):=by
  decide
theorem budget_partition:spent+tokens=7:=by decide
theorem mandatory_roots_in_core:mandatoryRoots ⊆ core.toFinset:=by decide
theorem mandatory_roots_three:∀ p ∈ mandatoryRoots,3 ∣ p+1:=by decide
theorem mandatory_roots_smooth:∀ p ∈ mandatoryRoots,
    ∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3:=by
  intro p hp
  simp only [mandatoryRoots,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact smooth_of_two_three (a:=1) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=2) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=4) (b:=1) (by norm_num)
  · exact smooth_of_two_three (a:=3) (b:=2) (by norm_num)
theorem optional_roots_ge_one:∀ p ∈ optionalRoots \ mandatoryRoots,1 ≤ beta p:=by
  intro p hp
  simp [optionalRoots] at hp
theorem exceptional_root_le_one:∀ p ∈ rootExceptions,
    p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
  intro p hp hpG hpF
  simp only [rootExceptions,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · exact False.elim (hpG (by decide))
  · norm_num [bv_53]
  · exact False.elim (hpG (by decide))
theorem root_cap :
    (∏ p ∈ mandatoryRoots,beta p)*(∏ p ∈ optionalRoots \ mandatoryRoots,beta p) *
      beta 31*beta 127*beta 8191*(32768/32767) <
        (1601/1000:ℚ)*rho^7:=by
  rw [optional_roots_diff]
  norm_num [mandatoryRoots,optionalRoots,rho,bv_5,bv_11,bv_23,bv_31,bv_47,bv_71,bv_127,bv_8191]
theorem contradiction:NumericalCase seedForbid core noSupplier:=by
  intro b R hR hdiv hlower hforbid hcore hnoSupplier
  have ctx0:CaseContext R seedForbid core noSupplier tokens :=
    case_context_of_divisibility R b seedForbid core noSupplier spent tokens
      hR hdiv hforbid hcore core_budget_spent budget_partition hnoSupplier
  have ctx:CaseContext R forbid core noSupplier tokens:=extend_context ctx0
  have h7:7 ∉ R:=hforbid 7 (by decide)
  have h17:17 ∉ R:=hforbid 17 (by decide)
  have hmajor:∀ p ∈ R,wf rho p ≤ beta p :=
    fun p hp => (bounds ctx p hp).1
  have hupper:∀ p ∈ R,beta p ≤ dp rho p :=
    fun p hp => (bounds ctx p hp).2
  have hGR:mandatoryRoots ⊆ R:=by
    intro p hp
    exact hcore (mandatory_roots_in_core hp)
  have hdisjoint:Disjoint R forbid.toFinset:=by
    apply disjoint_left.mpr
    intro p hp hpf
    exact ctx.absent p hp (by simpa using hpf)
  have hdefault:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ rootExceptions → dp rho p ≤ 1:=by
    intro p hp hp3 hleaf hpE
    exact three_root_default_124_le_one (hR p hp).1 (hR p hp).2.1
      (fun he => h17 (he ▸ hp)) hp3 hleaf hpE
  have hthree:∀ p ∈ R,3 ∣ p+1 →
      (∀ c:ℕ,c.Prime → c ≠ 2 → c ∣ p+1 → c=3) →
      p ∉ mandatoryRoots → p ∉ optionalRoots → beta p ≤ 1:=by
    intro p hp hp3 hleaf hpG hpF
    exact three_root_le_one_of_finite_exceptions
      (G:=mandatoryRoots) (F3:=optionalRoots) (E:=rootExceptions)
      hupper hdisjoint
      (fun q hq hqG hqF _ => exceptional_root_le_one q hq hqG hqF)
      hdefault hp hp3 hleaf hpG hpF
  exact certificate_contradiction hR h7 hdiv hlower rho rho_pos rho_le_one beta
    hmajor hupper (step ctx) mandatoryRoots optionalRoots hGR
    mandatory_roots_three mandatory_roots_smooth hthree optional_roots_ge_one
    (by norm_num [bv_31]) (by norm_num [bv_127]) (by norm_num [bv_8191]) root_cap
end E11Forest.Case_seeded_missing_367
namespace E11Forest
open scoped BigOperators
set_option maxRecDepth 4000 in
theorem five_donor_below_127 {q:ℕ} (hq:q.Prime) (h5:5 ∣ q+1)
    (hlt:q < 127):q ∈ ({19,29,59,79,89,109}:Finset ℕ):=by
  have hcheck:∀ p ∈ Finset.range 127,p.Prime → 5 ∣ p+1 →
      p ∈ ({19,29,59,79,89,109}:Finset ℕ):=by decide
  exact hcheck q (Finset.mem_range.mpr hlt) hq h5
theorem finish_from_cases
    (h_no5:NumericalCase [2,3,5,7,17,67,83,331,661]
      [] [])
    (h_no_donor:NumericalCase [2,3,7,17,67,83,331,661]
      [5] [5])
    (h_donor_ge127:NumericalCase [2,3,7,17,19,29,59,67,79,83,89,109,331,661]
      [5] [])
    (h_donor_59:NumericalCase [2,3,7,17,67,83,331,661]
      [5,59] [])
    (h_donor_79:NumericalCase [2,3,7,17,67,83,331,661]
      [5,79] [])
    (h_donor_89:NumericalCase [2,3,7,17,67,83,331,661]
      [5,89] [])
    (h_donor_109:NumericalCase [2,3,7,17,67,83,331,661]
      [5,11,109] [])
    (h_donor29_missing_11:NumericalCase [2,3,7,11,17,67,83,331,661]
      [5,29] [])
    (h_donor29_missing_23:NumericalCase [2,3,7,17,23,67,83,331,661]
      [5,29] [])
    (h_donor29_missing_31:NumericalCase [2,3,7,17,31,67,83,331,661]
      [5,29] [])
    (h_donor29_missing_43:NumericalCase [2,3,7,17,43,67,83,331,661]
      [5,29] [])
    (h_donor29_missing_47:NumericalCase [2,3,7,17,47,67,83,331,661]
      [5,29] [])
    (h_donor29_missing_61:NumericalCase [2,3,7,17,61,67,83,331,661]
      [5,29] [])
    (h_seeded_missing_71:NumericalCase [2,3,7,17,67,71,83,331,661]
      [5,11,23,29,31,43,47,61] [])
    (h_seeded_missing_127:NumericalCase [2,3,7,17,67,83,127,331,661]
      [5,11,23,29,31,43,47,61,71] [])
    (h_seeded_missing_283:NumericalCase [2,3,7,17,67,83,283,331,661]
      [5,11,23,29,31,43,47,61,71,127] [])
    (h_seeded_missing_367:NumericalCase [2,3,7,17,67,83,331,367,661]
      [5,11,23,29,31,43,47,61,71,127,283] [])
    : ∀ (b:ℕ) (R:Finset ℕ),
      (∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
        p ∉ ({7,17,67,83,331,661}:Finset ℕ)) →
      (∏ p ∈ R,(p+1)) ∣ 2^b*2187*(∏ p ∈ R,p) →
      1601*(∏ p ∈ R,p) ≤ 1000*(∏ p ∈ R,(p+1)) →
      19 ∈ R ∨ ({5,11,23,29,31,43,47,61,71,127,283,367}:Finset ℕ) ⊆ R:=by
  intro b R hR hdiv hlower
  classical
  by_cases h19:19 ∈ R
  · exact Or.inl h19
  right
  have hbasic:∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ p ≠ 3 :=
    fun p hp => ⟨(hR p hp).1,(hR p hp).2.1,(hR p hp).2.2.1⟩
  have h2:2 ∉ R:=fun hp => (hR 2 hp).2.1 rfl
  have h3:3 ∉ R:=fun hp => (hR 3 hp).2.2.1 rfl
  have h7:7 ∉ R:=fun hp => (hR 7 hp).2.2.2 (by decide)
  have h17:17 ∉ R:=fun hp => (hR 17 hp).2.2.2 (by decide)
  have h67:67 ∉ R:=fun hp => (hR 67 hp).2.2.2 (by decide)
  have h83:83 ∉ R:=fun hp => (hR 83 hp).2.2.2 (by decide)
  have h331:331 ∉ R:=fun hp => (hR 331 hp).2.2.2 (by decide)
  have h661:661 ∉ R:=fun hp => (hR 661 hp).2.2.2 (by decide)
  have h5:5 ∈ R:=by
    by_contra hn
    exact h_no5 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
      (by simp)
  obtain ⟨q,hq,hq5⟩:∃ q ∈ R,5 ∣ q+1:=by
    by_contra hn
    apply h_no_donor b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl; assumption)
    intro p hp r hr hd
    have hr5:r=5:=by simpa using hr
    subst r
    exact hn ⟨p,hp,hd⟩
  have hqlt:q < 127:=by
    by_contra hlt
    have hge:127 ≤ q:=by omega
    have hsmall:∀ r:ℕ,r < 127 → 5 ∣ r+1 → r ∉ R:=by
      intro r hr hd hrR
      have heq:=supplier_unique R b hbasic hdiv h5 hq hrR hq5 hd
      omega
    have h29abs:29 ∉ R:=hsmall 29 (by decide) (by decide)
    have h59abs:59 ∉ R:=hsmall 59 (by decide) (by decide)
    have h79abs:79 ∉ R:=hsmall 79 (by decide) (by decide)
    have h89abs:89 ∉ R:=hsmall 89 (by decide) (by decide)
    have h109abs:109 ∉ R:=hsmall 109 (by decide) (by decide)
    exact h_donor_ge127 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl; assumption)
      (by simp)
  have h29:29 ∈ R:=by
    have hm:=five_donor_below_127 (hbasic q hq).1 hq5 hqlt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (h19 hq)
    · exact hq
    · exact False.elim (h_donor_59 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm:p ∈ ([5,59]:List ℕ):=List.mem_toFinset.mp hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · exact False.elim (h_donor_79 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm:p ∈ ([5,79]:List ℕ):=List.mem_toFinset.mp hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · exact False.elim (h_donor_89 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm:p ∈ ([5,89]:List ℕ):=List.mem_toFinset.mp hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl <;> assumption)
        (by simp))
    · have h11:11 ∈ R:=supplier_closed R b (fun p hp => (hbasic p hp).1)
        hdiv hq (by decide) (by decide) (by decide) (by decide)
      exact False.elim (h_donor_109 b R hbasic hdiv hlower
        (by
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by
          intro p hp
          have hm:p ∈ ([5,11,109]:List ℕ):=List.mem_toFinset.mp hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
          rcases hm with rfl | rfl | rfl <;> assumption)
        (by simp))
  have h11:11 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_11 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h23:23 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_23 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h31:31 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_31 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h43:43 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_43 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h47:47 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_47 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h61:61 ∈ R:=by
    by_contra hn
    exact h_donor29_missing_61 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,29]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl <;> assumption)
      (by simp)
  have h71:71 ∈ R:=by
    by_contra hn
    exact h_seeded_missing_71 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,11,23,29,31,43,47,61]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h127:127 ∈ R:=by
    by_contra hn
    exact h_seeded_missing_127 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,11,23,29,31,43,47,61,71]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h283:283 ∈ R:=by
    by_contra hn
    exact h_seeded_missing_283 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,11,23,29,31,43,47,61,71,127]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  have h367:367 ∈ R:=by
    by_contra hn
    exact h_seeded_missing_367 b R hbasic hdiv hlower
      (by
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by
        intro p hp
        have hm:p ∈ ([5,11,23,29,31,43,47,61,71,127,283]:List ℕ):=List.mem_toFinset.mp hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by simp)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption
end E11Forest
theorem OMA.solution:OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R3.H1 :=
  E11Forest.finish_from_cases
    E11Forest.Case_no5.contradiction
    E11Forest.Case_no_donor.contradiction
    E11Forest.Case_donor_ge127.contradiction
    E11Forest.Case_donor_59.contradiction
    E11Forest.Case_donor_79.contradiction
    E11Forest.Case_donor_89.contradiction
    E11Forest.Case_donor_109.contradiction
    E11Forest.Case_donor29_missing_11.contradiction
    E11Forest.Case_donor29_missing_23.contradiction
    E11Forest.Case_donor29_missing_31.contradiction
    E11Forest.Case_donor29_missing_43.contradiction
    E11Forest.Case_donor29_missing_47.contradiction
    E11Forest.Case_donor29_missing_61.contradiction
    E11Forest.Case_seeded_missing_71.contradiction
    E11Forest.Case_seeded_missing_127.contradiction
    E11Forest.Case_seeded_missing_283.contradiction
    E11Forest.Case_seeded_missing_367.contradiction
