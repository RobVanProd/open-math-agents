import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factors

/-! Every second residual balance for Erdős 1052 with prime exponent
at least 2^200 contains the prime 127. Removing a large prime divisor
of the seed reduces the inventory for the remaining prime successors.
A finite case analysis with checked proper-divisor witnesses then rules
out the absence of 127. The terminal-product inequality is from
RobVanProd's PR 64540. The Mersenne geometric sum, dyadic enumeration
and block replay follow epowell40's PR 60061. -/
namespace ResidualSieve
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | s::ss =>
    let tail := splits ss
    tail.map (fun a => (a.1, s :: a.2)) ++ tail.map (fun a => (s*a.1, a.2))


open Finset
open scoped BigOperators
theorem splits_complete (F : List ℕ) (pr : ∀ s∈F, Nat.Prime s) {d e : ℕ}
    (h : F.prod = d*e) : ∃ L, (d,L) ∈ splits F ∧ L.prod=e ∧ ∀ s∈L, s∈F := by
  induction F generalizing d e with
  | nil =>
    have h' : d*e=1 := h.symm
    have de : d=1 ∧ e=1 := by simpa using h'
    obtain ⟨rfl,rfl⟩ := de
    exact ⟨[],by simp [splits],rfl,by simp⟩
  | cons s ss ih =>
    have prime := pr s (by simp)
    have tail : ∀ t∈ss, Nat.Prime t := fun t ht => pr _ (by simp [ht])
    change s*ss.prod=d*e at h
    have dvd : s∣d*e := ⟨_,h.symm⟩
    rcases prime.dvd_mul.mp dvd with hd|he
    · obtain ⟨a,rfl⟩ := hd
      rw [mul_assoc] at h
      obtain ⟨l,hl,eq,sub⟩ := ih tail (Nat.eq_of_mul_eq_mul_left prime.pos h)
      exact ⟨l,List.mem_append_right _ (List.mem_map.mpr ⟨(a,l),hl,rfl⟩),eq,
        fun t ht => List.mem_cons_of_mem _ (sub t ht)⟩
    · obtain ⟨a,rfl⟩ := he
      rw [mul_left_comm] at h
      obtain ⟨l,hl,eq,sub⟩ := ih tail (Nat.eq_of_mul_eq_mul_left prime.pos h)
      refine ⟨s::l,List.mem_append_left _ (List.mem_map.mpr ⟨(d,l),hl,rfl⟩),by simp [eq],?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simp
      · exact List.mem_cons_of_mem _ (sub _ ht)

structure Inventory (T : Finset ℕ) (F : List ℕ) (x : ℕ) : Prop where
  primes : ∀ r∈T, Nat.Prime r ∧ 3<r ∧ x<r
  factors : ∀ s∈F, Nat.Prime s ∧ s≤x
  supply : ∃ k, (∏ r∈T,(r+1)) ∣ 2^k*F.prod*(∏ r∈T,r)

theorem take_least {T F x} (I : Inventory T F x) (ne : T.Nonempty) :
    let r := T.min' ne
    ∃ j d L, r+1=2^j*d ∧ (d,L)∈splits F ∧ Inventory (T.erase r) (r::L) r := by
  classical
  let r := T.min' ne
  have hr : r∈T := Finset.min'_mem _ _
  obtain ⟨rp,r3,rx⟩ := I.primes r hr
  obtain ⟨j,d,odd,hd⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
  obtain ⟨k,supply⟩ := I.supply
  have dpos : 0<d := odd.pos
  change r+1=2^j*d at hd
  have dl : d∣r+1 := by rw [hd]; exact dvd_mul_left _ _
  have oddr := rp.odd_of_ne_two (by omega)
  have small : d<r := by
    have even : Even (r+1) := by obtain ⟨a,ha⟩ := oddr; exact ⟨a+1,by omega⟩
    have jne : j≠0 := by
      rintro rfl
      simp at hd
      obtain ⟨a,ha⟩ := odd
      obtain ⟨b,hb⟩ := even
      omega
    have two := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j by omega)
    change 2≤2^j at two
    nlinarith
  have cop : d.Coprime (∏ t∈T,t) := by
    apply Nat.Coprime.prod_right
    intro t ht
    have tl : r≤t := Finset.min'_le _ _ ht
    exact ((I.primes t ht).1.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd dpos h; omega)).symm
  have dF : d∣F.prod := by
    have h := (dl.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hr)).trans supply
    exact (Nat.coprime_two_left.mpr odd).symm.pow_right k |>.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right h)
  obtain ⟨e,he⟩ := dF
  obtain ⟨L,mem,eq,sub⟩ := splits_complete _ (fun s hs => (I.factors s hs).1) he
  refine ⟨j,d,L,hd,mem,?_,?_,?_⟩
  · intro t ht
    obtain ⟨diff,orig⟩ := Finset.mem_erase.mp ht
    have := Finset.min'_le T t orig
    exact ⟨(I.primes t orig).1,(I.primes t orig).2.1,lt_of_le_of_ne this diff.symm⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rp,le_rfl⟩
    · obtain ⟨pr,tx⟩ := I.factors _ (sub _ ht)
      exact ⟨pr,by omega⟩
  · refine ⟨k,?_⟩
    rw [← Finset.prod_erase_mul T (fun t : ℕ => t+1) hr,
        ← Finset.prod_erase_mul T (fun t : ℕ => t) hr, he] at supply
    have mid := (Nat.mul_dvd_mul_left (∏ t∈T.erase r,(t+1)) dl).trans supply
    have cancel : d*(∏ t∈T.erase r,(t+1)) ∣ d*(2^k*(r*e)*(∏ t∈T.erase r,t)) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mid
    simpa [eq] using Nat.dvd_of_mul_dvd_mul_left dpos cancel

theorem mixed_card {T F x} (I : Inventory T F x) (M : Finset ℕ) (sub : M⊆T)
    (term : ∀ t∈M, ∀ r∈T, ¬r∣t+1)
    (mixed : ∀ t∈M, ¬∃ j : ℕ, t+1=2^j) : M.card≤F.length := by
  classical
  have existsFactor (t : ℕ) (ht : t∈M) := ((t+1).eq_two_pow_or_exists_odd_prime_and_dvd).resolve_left (mixed t ht)
  choose! g gp gd go using existsFactor
  let W := ∏ t∈M,g t
  have wdiv : W∣∏ t∈T,(t+1) := (Finset.prod_dvd_prod_of_dvd _ _ gd).trans
    (Finset.prod_dvd_prod_of_subset M T (fun t => t+1) sub)
  obtain ⟨k,supply⟩ := I.supply
  have copR : W.Coprime (∏ r∈T,r) := by
    apply Nat.Coprime.prod_left
    intro t ht
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes (gp t ht) (I.primes r hr).1).mpr
      (fun e => term t ht r hr (e ▸ gd t ht))
  have cop2 : W.Coprime 2 := Nat.Coprime.prod_left (fun t ht => (Nat.coprime_two_left.mpr (go t ht)).symm)
  have dF := (cop2.pow_right k).dvd_of_dvd_mul_left (copR.dvd_of_dvd_mul_right (wdiv.trans supply))
  have fnz : F.prod≠0 := by
    intro h
    exact (I.factors 0 (List.prod_eq_zero_iff.mp h)).1.ne_zero rfl
  have card := (Nat.primeFactorsList_sublist_of_dvd dF fnz).length_le
  have left : (M.toList.map g).Perm W.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp [W,Finset.prod_map_toList]
    · intro q hq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      exact gp _ (Finset.mem_toList.mp ht)
  have right := (Nat.primeFactorsList_unique (show F.prod=F.prod from rfl) (fun s hs => (I.factors s hs).1)).length_eq
  have len := left.length_eq
  simpa using (show (M.toList.map g).length≤F.length by omega)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1 (leaf_product successor_growth)
-- The Mersenne geometric sum is from @epowell40's PR 60061.
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

def charge (r : ℕ) : ℚ := 2/((r:ℚ)+1)

theorem charge_product (E : Finset ℕ) (gt : ∀ r∈E, 1<r) :
    1-(∑ r∈E, charge r) ≤ ∏ r∈E,(1-charge r) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert t E ht ih =>
    rw [Finset.sum_insert ht, Finset.prod_insert ht]
    have pos := gt t (Finset.mem_insert_self _ _)
    have tt : (1:ℚ)<t := by exact_mod_cast pos
    have lim : charge t≤1 := by unfold charge; rw [div_le_iff₀ (by positivity)]; linarith
    have nonneg (r : ℕ) : 0≤charge r := by unfold charge; positivity
    have sum := Finset.sum_nonneg (s:=E) (fun r _ => nonneg r)
    have tail := ih (fun r hr => gt _ (Finset.mem_insert_of_mem hr))
    have h := mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr lim)
    nlinarith [mul_nonneg (nonneg t) sum]

theorem tail_price {T F x} (I : Inventory T F x) {K : ℕ} (hk : 0<K)
    (cut : ∀r∈T, K<r)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) :
    1 - (2*(F.length:ℚ)+4)/K ≤ ∏ r∈T,((r:ℚ)/(r+1)) := by
  classical
  let E := T.filter (fun t => ∀r∈T, ¬r∣t+1)
  let P := E.filter (fun t => ∃j : ℕ, t+1=2^j)
  let M := E \ P
  have eT : E⊆T := Finset.filter_subset _ _
  have pE : P⊆E := Finset.filter_subset _ _
  have mE : M⊆E := Finset.sdiff_subset
  have tr (r : ℕ) (hr : r∈T) := (I.primes r hr).2.1
  have kpos : 0<(K:ℚ) := by exact_mod_cast hk
  have leaf := leaf_product T E eT (fun r hr => by have := tr r hr; omega)
    (by
      intro i hi
      obtain ⟨it,ne⟩ := Finset.mem_sdiff.mp hi
      by_contra! no
      exact ne (Finset.mem_filter.mpr ⟨it,no⟩)) unique
    (fun r hr i hi => successor_growth (I.primes r hr).1 (I.primes i hi).1 (tr r hr) (tr i hi))
  have charges := charge_product E (fun r hr => by have := tr r (eT hr); omega)
  have pureBound := mersenne_sum P K hk (fun r hr =>
    ⟨cut r (eT (pE hr)),(Finset.mem_filter.mp hr).2⟩)
  have pureTotal : ∑r∈P,charge r ≤ 4/(K:ℚ) := by
    refine le_trans (Finset.sum_le_sum (g:=fun r => 2*pathWeight r) ?_) pureBound
    intro r hr
    have gt : (3:ℚ)<r := by exact_mod_cast tr r (eT (pE hr))
    unfold charge pathWeight
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have count := mixed_card I M (mE.trans eT) (fun t ht => (Finset.mem_filter.mp (mE ht)).2)
    (fun t ht h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨mE ht,h⟩))
  have mixedTotal : ∑r∈M,charge r ≤ (F.length:ℚ)*(2/K) := by
    have h := Finset.sum_le_sum (s:=M) (g:=fun _ => 2/(K:ℚ)) (f:=charge) (fun r hr => by
      have bound : (K:ℚ)<r := by exact_mod_cast cut r (eT (mE hr))
      unfold charge
      rw [div_le_div_iff₀ (by positivity) kpos]; linarith)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))
  have union : (∑r∈M,charge r)+(∑r∈P,charge r)=∑r∈E,charge r := Finset.sum_sdiff pE
  have total : (∑r∈E,charge r) ≤ (2*(F.length:ℚ)+4)/K := by
    rw [← union]
    calc _ ≤ (F.length:ℚ)*(2/K)+4/K := add_le_add mixedTotal pureTotal
         _ = _ := by ring
  have pTpos : 0 < ∏r∈T,(((r:ℚ)+1)/r) := by
    apply Finset.prod_pos
    intro r hr
    have h : (0:ℚ)<r := by exact_mod_cast (I.primes r hr).1.pos
    positivity
  have rev := one_div_le_one_div_of_le pTpos leaf
  rw [one_div,one_div,← Finset.prod_inv_distrib,← Finset.prod_inv_distrib] at rev
  have act : (∏r∈E,(1-charge r)) = ∏r∈E,((((r:ℚ)+1)/(r-1))⁻¹) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [inv_div,charge]
    field_simp
    ring
  rw [act] at charges
  simp only [inv_div] at rev charges
  exact (sub_le_sub_left total 1).trans (charges.trans rev)

def price (r : ℕ) : ℚ := (r:ℚ)/(r+1)
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1 (seed_three unique_parent)

theorem inverse_balance (p v c : ℕ) (R : Finset ℕ) (pv : v≤p) (cp : 0<c)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*c*(∏r∈R,r)) :
    (∏r∈R,price r)=((2:ℚ)^v/c)*(1+1/(2:ℚ)^p) := by
  have mass := congrArg (fun n : ℕ => (n:ℚ)) bal
  push_cast at mass
  have power : (2:ℚ)^(p-v)*2^v=2^p := by rw [←pow_add,Nat.sub_add_cancel pv]
  have cpos : (0:ℚ)<c := by exact_mod_cast cp
  let S := ∏r∈R,((r:ℚ)+1)
  let N := ∏r∈R,(r:ℚ)
  have sp : 0<S := Finset.prod_pos (fun r _ => by positivity)
  change ((2:ℚ)^p+1)*S=(2:ℚ)^(p-v)*c*N at mass
  simp only [price,Finset.prod_div_distrib]
  change N/S=_
  calc N/S = ((2:ℚ)^p+1)/(2^(p-v)*c) := by
         apply (div_eq_div_iff sp.ne' (by positivity)).mpr
         linarith only [mass]
       _ = _ := by rw [←power]; field_simp

theorem erase_seed {p q : ℕ} {R : Finset ℕ} (pp : p.Prime) (big : 2^200≤p)
    (pr : ∀r∈R, Nat.Prime r ∧ 107≤r)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-20)*1062153*(∏r∈R,r))
    (qr : q∈R) (qs : q∣2^p+1) (pd : 2*p∣q-1) (qm : q%3=2) :
    let T := R.erase q
    Inventory T [3,3,3,3,31,47] 106 ∧
    (∀r∈T, ∀i∈T, ∀j∈T, r∣i+1 → r∣j+1 → i=j) ∧
    (2:ℚ)^20/1062153 < ∏r∈T,price r ∧
    (∏r∈T,price r) ≤ ((2:ℚ)^20/1062153)*(1+1/(2:ℚ)^200)+1/(2:ℚ)^200 := by
  classical
  let T := R.erase q
  have qp := (pr q qr).1
  have qbig := (pr q qr).2
  have pbig : 20000<p := lt_of_lt_of_le (by decide : 20000<(2:ℕ)^200) big
  have qgt : 2^200<q := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt qp.one_lt) pd
    omega
  have three := seed_three p (pp.odd_of_ne_two (by omega))
  have co := (Nat.coprime_primes Nat.prime_three qp).mpr (by omega)
  have tq := co.mul_dvd_of_dvd_of_dvd three qs
  have tq' : 3∣q+1 := by omega
  have supply : 9*q*(∏r∈T,(r+1)) ∣ 2^(p-20)*1062153*(∏r∈R,r) := by
    rw [←bal, ←Finset.prod_erase_mul R (fun t : ℕ => t+1) qr]
    change _ ∣ (2^p+1)*((∏r∈T,(r+1))*(q+1))
    have h := Nat.mul_dvd_mul tq (Nat.mul_dvd_mul (dvd_refl (∏r∈T,(r+1))) tq')
    convert h using 1 <;> ring
  have can : (9*q)*(∏r∈T,(r+1)) ∣ (9*q)*(2^(p-20)*118017*(∏r∈T,r)) := by
    rw [←Finset.prod_erase_mul R (fun r : ℕ => r) qr] at supply
    convert supply using 1 <;> ring
  have inventory : Inventory T [3,3,3,3,31,47] 106 := by
    refine ⟨?_,by decide,p-20,?_⟩
    · intro r hr
      obtain ⟨rp,rb⟩ := pr r (Finset.mem_erase.mp hr).2
      exact ⟨rp,by omega,by omega⟩
    · exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<9*q) can
  have nd (r : ℕ) (hr : r∈R) : ¬r∣1062153 := by
    obtain ⟨rp,rb⟩ := pr r hr
    intro h
    change r∣3^6*31*47 at h
    rcases rp.dvd_mul.mp h with h|h
    · rcases rp.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0<3) (rp.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by decide : 0<31) h; omega
    · have := Nat.le_of_dvd (by decide : 0<47) h; omega
  have unique := unique_parent (R:=R) (D:=2^p+1) (k:=p-20) (c:=1062153)
    (fun r hr => ⟨(pr r hr).1,by have := (pr r hr).2; omega,nd r hr⟩)
    (by decide) (by positivity) bal
  have interval := inverse_balance p 20 1062153 R (by omega) (by decide) bal
  let a : ℚ := 2^20/1062153
  let t := ∏r∈T,price r
  have split : t*price q=∏r∈R,price r := Finset.prod_erase_mul R price qr
  have hprod : t*price q=a*(1+1/(2:ℚ)^p) := split.trans interval
  have tl : t≤1 := Finset.prod_le_one
    (fun r _ => by unfold price; positivity)
    (fun r _ => by unfold price; rw [div_le_iff₀ (by positivity)]; linarith)
  have tn : 0≤t := Finset.prod_nonneg (fun r _ => by unfold price; positivity)
  have qpos : (0:ℚ)<q := by exact_mod_cast qp.pos
  have diff : t=t*price q + t/((q:ℚ)+1) := by unfold price; field_simp
  have ap : 0<a := by norm_num [a]
  have subpos : 0≤t/((q:ℚ)+1) := by positivity
  have additional : t/((q:ℚ)+1) ≤ 1/(2:ℚ)^200 := by
    have powle : (2:ℚ)^200 ≤ q := by exact_mod_cast qgt.le
    calc _ ≤ 1/((q:ℚ)+1) := div_le_div_of_nonneg_right tl (by positivity)
         _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)
  have pw : (2:ℚ)^200≤2^p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hhi := one_div_le_one_div_of_le (by positivity : 0<(2:ℚ)^200) pw
  refine ⟨inventory,fun r hr i hi j hj => unique r (Finset.mem_erase.mp hr).2 i
    (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2,?_,?_⟩
  · change a<t
    calc a = a*1 := (mul_one _).symm
         _ < a*(1+1/(2:ℚ)^p) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (by positivity)) ap
         _ ≤ t := by rw [diff,hprod]; exact le_add_of_nonneg_right subpos
  · change t≤a*(1+1/(2:ℚ)^200)+1/(2:ℚ)^200
    rw [diff,hprod]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hhi 1) ap.le) additional

theorem v20_seed_inventory {p : ℕ} {R : Finset ℕ} (pp : p.Prime) (big : 2^200≤p)
    (pm : p%3=2) (pr : ∀r∈R, Nat.Prime r ∧ 107≤r)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-20)*1062153*(∏r∈R,r)) :
    ∃q∈R, 2^200<q ∧ Inventory (R.erase q) [3,3,3,3,31,47] 106 ∧
    (∀r∈R.erase q, ∀i∈R.erase q, ∀j∈R.erase q, r∣i+1 → r∣j+1 → i=j) ∧
    (2:ℚ)^20/1062153 < ∏r∈R.erase q, price r ∧
    (∏r∈R.erase q, price r) ≤ ((2:ℚ)^20/1062153)*(1+1/(2:ℚ)^200)+1/(2:ℚ)^200 := by
  have pb : 20000<p := lt_of_lt_of_le (by decide : 20000<(2:ℕ)^200) big
  obtain ⟨⟨q,qr,qs,pd,qm,_⟩,_⟩ := ResidualRoots.window_support p R pp pb pm (fun r hr => (pr r hr).1) bal
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (pr q qr).1.one_lt) pd
  exact ⟨q,qr,by omega,erase_seed pp big pr bal qr qs pd qm⟩
end ResidualSieve

namespace ReservedCase
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | s::ss =>
    let tail := splits ss
    tail.map (fun a => (a.1, s :: a.2)) ++ tail.map (fun a => (s*a.1, a.2))


structure State where
  cut : ℕ
  factors : List ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq, Repr


def highNum : ℕ := 2^20*(2^200+1)+1062153
def highDen : ℕ := 1062153*2^200

def above (s : State) : Bool := decide (1062153*s.num≤2^20*s.den)
def allowance (s : State) : ℕ := 2*s.factors.length+4
def threshold (s : State) : ℕ := max s.cut
  (allowance s*s.num*highDen/(s.num*highDen-s.den*highNum)+1)
def adequate (s : State) (k : ℕ) : Bool :=
  decide (allowance s<k ∧ s.den*highNum*k<s.num*highDen*(k-allowance s))


def extend (s : State) (q : ℕ) (L : List ℕ) : State :=
  ⟨q,q::L,s.num*q,s.den*(q+1)⟩


def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t


def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def keep (factor : ℕ → ℕ) (cut q : ℕ) : Bool :=
  decide (cut<q ∧ q%2=1 ∧ q≠127) && !properFactor q (factor q)


def choices : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | s::ss =>
    let tail := choices ss
    let out := tail.map (fun a => (a.1,s::a.2)) ++ tail.map (fun a => (s*a.1,a.2))
    if ss.contains s then out.eraseDups else out


def shiftStart (cut d : ℕ) : ℕ := ((cut+1)/d).log2

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  (choices s.factors).flatMap fun (d,L) =>
    ((doubles (k+1) (2^(shiftStart s.cut d)*d) ((k+1).log2+1)).filter (fun y => keep factor s.cut (y-1))).map
      (fun y => extend s (y-1) L)


def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | j+1,s => stop s || above s || (let k := threshold s;
                                    adequate s k && (branches factor s k).all (walk factor stop j))


inductive Closed (factor : ℕ → ℕ) : State → Prop where
  | high (s : State) : above s=true → Closed factor s
  | branch (s : State) (k : ℕ) : adequate s k=true →
      (∀t∈branches factor s k, Closed factor t) → Closed factor s

theorem runClosed (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀s, stop s=true → Closed factor s) (j : ℕ) (s : State) :
    walk factor stop j s=true → Closed factor s := by
  induction j generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · exact Closed.high s ha
  | succ j ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · exact Closed.high s ha
    · obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp h
      exact Closed.branch s _ ok (fun t ht => ih t (List.all_eq_true.mp all t ht))
open Finset
open ResidualSieve (Inventory price take_least tail_price)
theorem splits_agree (F : List ℕ) : splits F = ResidualSieve.splits F := by
  induction F with
  | nil => rfl
  | cons s ss ih => simp only [splits, ResidualSieve.splits, ih]
def lower : ℚ := 2^20/1062153
def upper : ℚ := (highNum:ℚ)/highDen
def Fits (s : State) (T : Finset ℕ) : Prop :=
  Inventory T s.factors s.cut ∧
  (∀r∈T, ∀i∈T, ∀j∈T, r∣i+1 → r∣j+1 → i=j) ∧
  0<s.den ∧
  lower < ((s.num:ℚ)/s.den)*(∏r∈T,price r) ∧
  ((s.num:ℚ)/s.den)*(∏r∈T,price r) ≤ upper
def impossible (s : State) : Prop := ∀ T, 127∉T → ¬Fits s T
theorem when_above {s : State} (h : above s=true) : impossible s := by
  intro T no127 fit
  obtain ⟨I,_,den,lo,_⟩ := fit
  have cmp : 1062153*s.num≤2^20*s.den := of_decide_eq_true h
  have d : (0:ℚ)<s.den := by exact_mod_cast den
  have pre : (s.num:ℚ)/s.den≤lower := by
    rw [lower,div_le_div_iff₀ d (by norm_num)]
    exact_mod_cast (by simpa only [Nat.mul_comm] using cmp : s.num*1062153≤2^20*s.den)
  have tail : (∏r∈T,price r) ≤ 1 := Finset.prod_le_one
    (fun r _ => by unfold price; positivity) (fun r _ => by
      unfold price; rw [div_le_iff₀ (by positivity)]; linarith)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left tail (by positivity : 0≤(s.num:ℚ)/s.den)).trans
    (by simpa using pre))) lo

theorem has_least {s : State} {T : Finset ℕ} (fit : Fits s T) {k : ℕ} (ok : adequate s k=true) :
    ∃ hn : T.Nonempty, T.min' hn≤k := by
  obtain ⟨I,unique,den,_,hi⟩ := fit
  have ok' : allowance s<k ∧ s.den*highNum*k<s.num*highDen*(k-allowance s) := of_decide_eq_true ok
  have kp : 0<k := by omega
  have small : ∃ r∈T, r≤k := by
    by_contra! no
    have h := tail_price I kp no unique
    have qk : (0:ℚ)<k := by exact_mod_cast kp
    have qd : (0:ℚ)<s.den := by exact_mod_cast den
    have hd : (0:ℚ)<highDen := by norm_num [highDen]
    have cross : (s.den:ℚ)*highNum*k < (s.num:ℚ)*highDen*((k:ℚ)-allowance s) := by
      rw [←Nat.cast_sub ok'.1.le]
      exact_mod_cast ok'.2
    have a : 1-(2*(s.factors.length:ℚ)+4)/k = ((k:ℚ)-allowance s)/k := by
      simp only [allowance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    have strict : upper < ((s.num:ℚ)/s.den)*(((k:ℚ)-allowance s)/k) := by
      rw [upper,div_mul_div_comm,div_lt_div_iff₀ hd (mul_pos qd qk)]
      linarith
    rw [a] at h
    exact (not_lt_of_ge hi) (strict.trans_le (mul_le_mul_of_nonneg_left h (by positivity)))
  obtain ⟨r,hr,lim⟩ := small
  exact ⟨⟨r,hr⟩,(Finset.min'_le _ _ hr).trans lim⟩

theorem extend_fits {s : State} {T : Finset ℕ} (fit : Fits s T) {q : ℕ}
    (hq : q∈T) {L : List ℕ} (inv : Inventory (T.erase q) (q::L) q) :
    Fits (extend s q L) (T.erase q) := by
  obtain ⟨_,unique,den,lo,hi⟩ := fit
  have ratio : (((s.num*q:ℕ):ℚ)/((s.den*(q+1):ℕ):ℚ))*(∏r∈T.erase q,price r) =
      ((s.num:ℚ)/s.den)*(∏r∈T,price r) := by
    rw [←Finset.prod_erase_mul T price hq]
    push_cast
    unfold price
    have d : (s.den:ℚ)≠0 := by exact_mod_cast den.ne'
    field_simp
  refine ⟨inv,fun r hr i hi j hj => unique r (Finset.mem_erase.mp hr).2 i
    (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2, Nat.mul_pos den (by omega),?_,?_⟩
  · exact ratio ▸ lo
  · exact ratio ▸ hi

-- The dyadic enumerator and block replay pattern follow @epowell40's PR 60061.
theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

theorem keep_prime (factor : ℕ → ℕ) {cut q : ℕ} (pr : q.Prime) (gt : 3<q) (cutLt : cut<q) (avoid : q≠127) :
    keep factor cut q = true := by
  have odd := pr.odd_of_ne_two (by omega)
  obtain ⟨a,eq⟩ := odd
  have no : ¬(1<factor q ∧ factor q<q ∧ factor q∣q) := by
    rintro ⟨l,h,d⟩
    rcases (Nat.dvd_prime pr).mp d with e|e <;> omega
  simp [keep,properFactor,cutLt,show q%2=1 by omega,no,avoid]

theorem choices_mem {F : List ℕ} {a : ℕ × List ℕ} :
    a∈choices F ↔ a∈splits F := by
  induction F generalizing a with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : ss.contains s = true <;>
      simp only [choices,splits,h,Bool.false_eq_true,ite_true,ite_false,List.mem_eraseDups,List.mem_append,List.mem_map,ih]

theorem branch_sound (factor : ℕ → ℕ) (s : State) (k : ℕ) (ok : adequate s k=true)
    (next : ∀t∈branches factor s k, impossible t) : impossible s := by
  intro T no127 fit
  obtain ⟨ne,lim⟩ := has_least fit ok
  let r := T.min' ne
  have hr : r∈T := Finset.min'_mem _ _
  obtain ⟨pr,gt,cut⟩ := fit.1.primes r hr
  obtain ⟨j,d,L,hd,mem,inv⟩ := take_least fit.1 ne
  change r+1=2^j*d at hd
  have dp : 0<d := by
    by_contra! h
    have dz : d=0 := by omega
    simp [dz] at hd
  have hc : 2^j*d≤k+1 := by rw [← hd]; change r≤k at lim; omega
  have ej : j ≤ (k+1).log2 := (Nat.le_log2 (by omega)).mpr
    ((Nat.le_mul_of_pos_right _ dp).trans hc)
  apply next (extend s r L) _ (T.erase r) (fun h => no127 (Finset.mem_erase.mp h).2) (extend_fits fit hr inv)
  apply List.mem_flatMap.mpr
  refine ⟨(d,L),choices_mem.mpr (by simpa only [splits_agree] using mem),?_⟩
  apply List.mem_map.mpr
  refine ⟨r+1,List.mem_filter.mpr ⟨?_,by simpa using keep_prime factor pr gt cut (fun h => no127 (h ▸ hr))⟩,by simp⟩
  rw [hd]
  let b := shiftStart s.cut d
  have step : (s.cut+1)/d ≤ 2^j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    change s.cut+1 < (2^j+1)*d
    rw [Nat.add_mul,one_mul,←hd]
    omega
  have bj : b≤j := by
    by_cases zero : (s.cut+1)/d=0
    · simp [b,shiftStart,zero]
    · have le := (Nat.le_log2 (by positivity : (2:ℕ)^j≠0)).mpr ((Nat.log2_self_le zero).trans step)
      simpa [b,shiftStart] using le
  have eq : 2^(j-b)*(2^b*d)=2^j*d := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel bj]
  rw [←eq] at hc ⊢
  exact doubles_complete (by omega) hc


theorem closed_impossible {w : ℕ → ℕ} {s : State} (h : Closed w s) : impossible s := by
  induction h with
  | high s ok => exact when_above ok
  | branch s k ok next ih => exact branch_sound w s k ok ih
private def factorGroup0 (n : ℕ) : ℕ :=
  (if n < 15853 then (if n < 12013 then (if n < 9167 then (if n < 6847 then 37 else 41) else (if n < 10057 then 89 else (if n < 11653 then 89 else 43))) else (if n < 12247 then (if n < 12031 then 41 else 53) else (if n < 13483 then 37 else (if n < 13511 then 97 else 59)))) else (if n < 24511 then (if n < 18023 then (if n < 15871 then 83 else 59) else (if n < 23791 then 67 else (if n < 24487 then 37 else 47))) else (if n < 35647 then (if n < 32761 then 127 else 181) else (if n < 36031 then 43 else (if n < 47561 then 137 else 199)))))

private def factorGroup1 (n : ℕ) : ℕ :=
  (if n < 96127 then (if n < 54023 then (if n < 49141 then (if n < 47611 then 181 else 47) else (if n < 53071 then 157 else (if n < 53947 then 73 else 73))) else (if n < 73343 then (if n < 71051 then 89 else 227) else (if n < 82111 then 71 else (if n < 95167 then 157 else 59)))) else (if n < 146687 then (if n < 98303 then (if n < 98291 then 97 else 227) else (if n < 107803 then 197 else (if n < 144127 then 67 else 101))) else (if n < 147071 then (if n < 146903 then 47 else 41) else (if n < 186463 then 61 else (if n < 189781 then 199 else 173)))))

private def factorGroup2 (n : ℕ) : ℕ :=
  (if n < 294143 then (if n < 215581 then (if n < 195847 then (if n < 195583 then 43 else 131) else (if n < 196093 then 151 else (if n < 196607 then 157 else 421))) else (if n < 284827 then (if n < 215807 then 193 else 67) else (if n < 287743 then 41 else (if n < 293771 then 59 else 263)))) else (if n < 380927 then (if n < 380671 then (if n < 328183 then 107 else 307) else (if n < 380921 then 151 else (if n < 380923 then 313 else 113))) else (if n < 392191 then (if n < 391927 then 167 else 349) else (if n < 418003 then 173 else (if n < 418127 then 43 else 461)))))

private def factorGroup3 (n : ℕ) : ℕ :=
  (if n < 759127 then (if n < 585223 then (if n < 507391 then (if n < 438917 then 59 else 67) else (if n < 557503 then 67 else (if n < 568291 then 79 else 739))) else (if n < 588281 then (if n < 587567 then 599 else 367) else (if n < 643711 then 241 else (if n < 757123 then 241 else 47)))) else (if n < 857971 then (if n < 761791 then (if n < 760831 then 73 else 37) else (if n < 786287 then 281 else (if n < 849151 then 37 else 41))) else (if n < 860983 then (if n < 858733 then 83 else 37) else (if n < 862457 then 349 else (if n < 863221 then 127 else 269)))))

private def factorGroup4 (n : ℕ) : ℕ :=
  (if n < 1287721 then (if n < 1173247 then (if n < 1015621 then (if n < 1015543 then 113 else 211) else (if n < 1139311 then 1487 else (if n < 1152511 then 73 else 101))) else (if n < 1175087 then (if n < 1173503 then 193 else 199) else (if n < 1175423 then 113 else (if n < 1176563 then 47 else 37)))) else (if n < 1566973 then (if n < 1522687 then (if n < 1517821 then 43 else 83) else (if n < 1523111 then 349 else (if n < 1540093 then 67 else 271))) else (if n < 1572541 then (if n < 1567231 then 373 else 661) else (if n < 1572863 then 89 else (if n < 1672387 then 71 else 67)))))

private def factorGroup5 (n : ℕ) : ℕ :=
  (if n < 2983423 then (if n < 2305663 then (if n < 2031583 then (if n < 1755671 then 149 else 167) else (if n < 2031607 then 1051 else (if n < 2096767 then 3461 else 233))) else (if n < 2353151 then (if n < 2352127 then 1873 else 37) else (if n < 2576201 then 2671 else (if n < 2621071 then 1093 else 373)))) else (if n < 3133567 then (if n < 3042271 then (if n < 3030787 then 53 else 173) else (if n < 3046223 then 197 else (if n < 3046271 then 109 else 157))) else (if n < 3133693 then (if n < 3133687 then 37 else 577) else (if n < 3133951 then 79 else (if n < 3145151 then 379 else 41)))))

private def factorGroup6 (n : ℕ) : ℕ :=
  (if n < 4193767 then (if n < 3431887 then (if n < 3327601 then (if n < 3145343 then 761 else 61) else (if n < 3344927 then 41 else (if n < 3396607 then 43 else 193))) else (if n < 3452863 then (if n < 3449311 then 263 else 1061) else (if n < 4058623 then 863 else (if n < 4063231 then 2969 else 2593)))) else (if n < 5152033 then (if n < 4544263 then (if n < 4458907 then 41 else 37) else (if n < 4611583 then 1061 else (if n < 4692991 then 53 else 53))) else (if n < 6056227 then (if n < 5160541 then 577 else 67) else (if n < 6060811 then 337 else (if n < 6063103 then 89 else 151)))))

private def factorGroup7 (n : ℕ) : ℕ :=
  (if n < 8125471 then (if n < 6290287 then (if n < 6084607 then (if n < 6084223 then 181 else 239) else (if n < 6092431 then 211 else (if n < 6092543 then 193 else 577))) else (if n < 6689827 then (if n < 6291407 then 1019 else 1873) else (if n < 6898687 then 277 else (if n < 7012351 then 37 else 37)))) else (if n < 9385951 then (if n < 8388607 then (if n < 8387551 then 1321 else 137) else (if n < 9091217 then 47 else (if n < 9206683 then 41 else 53))) else (if n < 9401087 then (if n < 9401081 then 487 else 47) else (if n < 9403391 then 53 else (if n < 9412607 then 41 else 223)))))

private def factorGroup8 (n : ℕ) : ℕ :=
  (if n < 12541951 then (if n < 12185087 then (if n < 12173311 then (if n < 12168703 then 499 else 89) else (if n < 12181501 then 7547 else (if n < 12185071 then 103 else 53))) else (if n < 12186623 then (if n < 12186617 then 73 else 197) else (if n < 12534733 then 463 else (if n < 12534751 then 449 else 113)))) else (if n < 13739743 then (if n < 12582887 then (if n < 12548611 then 563 else 71) else (if n < 13376723 then 47 else (if n < 13586431 then 53 else 47))) else (if n < 13761931 then (if n < 13758883 then 59 else 233) else (if n < 13775743 then 113 else (if n < 13799327 then 271 else 101)))))

private def factorGroup9 (n : ℕ) : ℕ :=
  (if n < 17839543 then (if n < 16250881 then (if n < 14031617 then (if n < 13811711 then 137 else 41) else (if n < 14044993 then 2657 else (if n < 15394303 then 383 else 677))) else (if n < 16775167 then (if n < 16775071 then 37 else 1447) else (if n < 16777087 then 1531 else (if n < 17817517 then 71 else 433)))) else (if n < 18412243 then (if n < 18158743 then (if n < 18157987 then 79 else 139) else (if n < 18164863 then 307 else (if n < 18188461 then 113 else 41))) else (if n < 18703483 then (if n < 18439807 then 269 else 67) else (if n < 18776063 then 101 else (if n < 18802103 then 89 else 293)))))

private def factorGroup10 (n : ℕ) : ℕ :=
  (if n < 20643383 then (if n < 20588263 then (if n < 18806783 then (if n < 18802163 then 311 else 157) else (if n < 18822151 then 541 else (if n < 18825203 then 1571 else 1373))) else (if n < 20609101 then (if n < 20603551 then 73 else 353) else (if n < 20609647 then 41 else (if n < 20609663 then 83 else 173)))) else (if n < 24344503 then (if n < 24288031 then (if n < 20968543 then 367 else 19763) else (if n < 24288127 then 41 else (if n < 24343651 then 3187 else 83))) else (if n < 24369791 then (if n < 24363007 then 127 else 4969) else (if n < 24374431 then 37 else (if n < 25068541 then 101 else 89)))))

private def factorGroup11 (n : ℕ) : ℕ :=
  (if n < 26724223 then (if n < 25162723 then (if n < 25080841 then (if n < 25075711 then 1307 else 83) else (if n < 25160671 then 59 else (if n < 25161151 then 2531 else 2027))) else (if n < 25162751 then (if n < 25162727 then 227 else 113) else (if n < 25165631 then 787 else (if n < 26720851 then 233 else 53)))) else (if n < 27598651 then (if n < 27525391 then (if n < 27172801 then 67 else 197) else (if n < 27594751 then 41 else (if n < 27598631 then 1823 else 1447))) else (if n < 27623143 then (if n < 27617803 then 1021 else 1063) else (if n < 27623383 then 197 else (if n < 27623423 then 2311 else 37)))))

private def factorGroup12 (n : ℕ) : ℕ :=
  (if n < 37545251 then (if n < 35679103 then (if n < 29826463 then (if n < 28049023 then 47 else 3217) else (if n < 32505721 then 113 else (if n < 33550207 then 37 else 761))) else (if n < 36317503 then (if n < 36315211 then 2999 else 3923) else (if n < 36364871 then 139 else (if n < 37543423 then 103 else 593)))) else (if n < 37650407 then (if n < 37552127 then (if n < 37551103 then 103 else 157) else (if n < 37613567 then 1283 else (if n < 37642771 then 2861 else 521))) else (if n < 41219231 then (if n < 41197003 then 73 else 317) else (if n < 41219263 then 73 else (if n < 41219327 then 71 else 43)))))

private def factorGroup13 (n : ℕ) : ℕ :=
  (if n < 48740297 then (if n < 48613423 then (if n < 48504067 then (if n < 48492607 then 997 else 37) else (if n < 48576013 then 1847 else (if n < 48576193 then 2789 else 4357))) else (if n < 48692983 then (if n < 48684331 then 2767 else 1361) else (if n < 48693247 then 8221 else (if n < 48739583 then 251 else 71)))) else (if n < 50143231 then (if n < 48746471 then (if n < 48740303 then 449 else 3061) else (if n < 49283071 then 1619 else (if n < 50139007 then 13469 else 53))) else (if n < 50321407 then (if n < 50200063 then 233 else 53) else (if n < 50323453 then 22739 else (if n < 50325427 then 197 else 61)))))

private def factorGroup14 (n : ℕ) : ℕ :=
  (if n < 55240103 then (if n < 50331647 then (if n < 50331263 then (if n < 50331251 then 1201 else 2707) else (if n < 50331503 then 97 else (if n < 50331583 then 53 else 1289))) else (if n < 53500151 then (if n < 53241631 then 7669 else 37) else (if n < 55065883 then 313 else (if n < 55230463 then 587 else 89)))) else (if n < 64987063 then (if n < 55246847 then (if n < 55242751 then 317 else 5147) else (if n < 56091967 then 3119 else (if n < 56098681 then 53 else 1181))) else (if n < 64999807 then (if n < 64987393 then 53 else 149) else (if n < 65003527 then 16141 else (if n < 65011207 then 313 else 89)))))

private def factorGroup15 (n : ℕ) : ℕ :=
  (if n < 82223971 then (if n < 72849661 then (if n < 71270071 then (if n < 67096573 then 83 else 397) else (if n < 72723043 then 97 else (if n < 72849631 then 4007 else 113))) else (if n < 75087871 then (if n < 74816227 then 41 else 3023) else (if n < 75205631 then 5701 else (if n < 75288607 then 17011 else 3271)))) else (if n < 82436407 then (if n < 82392703 then (if n < 82352323 then 821 else 89) else (if n < 82414207 then 859 else (if n < 82432543 then 37 else 53))) else (if n < 97009663 then (if n < 96984451 then 37 else 971) else (if n < 97152247 then 53 else (if n < 97352701 then 41 else 1327)))))

private def factorGroup16 (n : ℕ) : ℕ :=
  (if n < 100401151 then (if n < 100138243 then (if n < 97492991 then (if n < 97492937 then 5351 else 1409) else (if n < 97497727 then 4339 else (if n < 100126783 then 43 else 11369))) else (if n < 100277887 then (if n < 100274221 then 37 else 2971) else (if n < 100290601 then 1777 else (if n < 100302847 then 379 else 887)))) else (if n < 110204827 then (if n < 100662503 then (if n < 100651007 then 131 else 6761) else (if n < 110080063 then 41 else (if n < 110101567 then 47 else 223))) else (if n < 112220903 then (if n < 110394527 then 83 else 8941) else (if n < 112338493 then 1663 else (if n < 112363007 then 137 else 401)))))

private def factorGroup17 (n : ℕ) : ℕ :=
  (if n < 142667071 then (if n < 134193151 then (if n < 129990583 then (if n < 129989623 then 373 else 2239) else (if n < 130022407 then 37 else (if n < 130022911 then 139 else 577))) else (if n < 134216671 then (if n < 134200831 then 1381 else 41) else (if n < 142558111 then 229 else (if n < 142559167 then 67 else 1021)))) else (if n < 145502263 then (if n < 145306687 then (if n < 142721023 then 13759 else 89) else (if n < 145317763 then 6857 else (if n < 145416703 then 149 else 271))) else (if n < 145837973 then (if n < 145699327 then 61 else 233) else (if n < 147364927 then 102199 else (if n < 147519487 then 2027 else 3767)))))

private def factorGroup18 (n : ℕ) : ℕ :=
  (if n < 194304511 then (if n < 164841343 then (if n < 150416807 then (if n < 150411251 then 4817 else 151) else (if n < 150601721 then 1607 else (if n < 164301637 then 71 else 41))) else (if n < 193942927 then (if n < 165135811 then 21023 else 1487) else (if n < 194016271 then 101 else (if n < 194018563 then 37 else 139)))) else (if n < 194985887 then (if n < 194705023 then (if n < 194305021 then 1087 else 2003) else (if n < 194706943 then 41 else (if n < 194707453 then 3331 else 2273))) else (if n < 195018751 then (if n < 194985983 then 53 else 79) else (if n < 200241343 then 5323 else (if n < 200252803 then 461 else 1487)))))

private def factorGroup19 (n : ℕ) : ℕ :=
  (if n < 220987391 then (if n < 212959651 then (if n < 200667127 then (if n < 200572927 then 331 else 11813) else (if n < 201285631 then 15649 else (if n < 201326591 then 47 else 1223))) else (if n < 220213561 then (if n < 220190911 then 199 else 47) else (if n < 220411903 then 401 else (if n < 220789027 then 71 else 37)))) else (if n < 259948543 then (if n < 224394733 then (if n < 224394727 then 59 else 167) else (if n < 224628223 then 83 else (if n < 259704373 then 6287 else 41))) else (if n < 285080287 then (if n < 260046343 then 67 else 127) else (if n < 285116191 then 811 else (if n < 285440923 then 37 else 43)))))

private def factorGroup20 (n : ℕ) : ℕ :=
  (if n < 300355903 then (if n < 294612763 then (if n < 290612611 then (if n < 290539267 then 131 else 131) else (if n < 290914391 then 277 else (if n < 291398647 then 1429 else 61))) else (if n < 299267203 then (if n < 295036927 then 193 else 37) else (if n < 299341183 then 53 else (if n < 299432983 then 71 else 67)))) else (if n < 301203437 then (if n < 300417023 then (if n < 300406783 then 43 else 157) else (if n < 300798181 then 37 else (if n < 300834623 then 41 else 67))) else (if n < 329748511 then (if n < 319235107 then 59 else 241) else (if n < 330196183 then 163 else (if n < 387891967 then 43 else 1951)))))

private def factorGroup21 (n : ℕ) : ℕ :=
  (if n < 401047741 then (if n < 388901263 then (if n < 388608223 then (if n < 388608127 then 251 else 41) else (if n < 388608511 then 569 else (if n < 388608991 then 6599 else 181))) else (if n < 389512183 then (if n < 389414911 then 811 else 61) else (if n < 389808127 then 397 else (if n < 389990911 then 13183 else 113)))) else (if n < 401604607 then (if n < 401111551 then (if n < 401096671 then 1607 else 1009) else (if n < 401113087 then 2269 else (if n < 401145343 then 47 else 97))) else (if n < 402522121 then (if n < 402513931 then 127 else 157) else (if n < 402652031 then 53 else (if n < 402652387 then 967 else 43)))))

private def factorGroup22 (n : ℕ) : ℕ :=
  (if n < 519833623 then (if n < 440406271 then (if n < 428127103 then (if n < 427587583 then 47 else 11003) else (if n < 439278607 then 33083 else (if n < 440378767 then 557 else 47))) else (if n < 441974263 then (if n < 441578047 then 523 else 97) else (if n < 448786423 then 269 else (if n < 448804021 then 181 else 113)))) else (if n < 536803327 then (if n < 520089631 then (if n < 520029703 then 269 else 479) else (if n < 520091581 then 587 else (if n < 520091647 then 347 else 37))) else (if n < 570232447 then (if n < 536870911 then 5197 else 233) else (if n < 570865663 then 1429 else (if n < 579876763 then 457 else 53)))))

private def factorGroup23 (n : ℕ) : ℕ :=
  (if n < 659152063 then (if n < 600833983 then (if n < 598584067 then (if n < 590249983 then 151 else 59) else (if n < 598865983 then 53 else (if n < 600711043 then 3187 else 353))) else (if n < 602284351 then (if n < 601669247 then 151 else 37) else (if n < 657206551 then 977 else (if n < 657791773 then 67 else 1223)))) else (if n < 779091967 then (if n < 777216247 then (if n < 659507711 then 79 else 71) else (if n < 777220033 then 313 else (if n < 779087863 then 67 else 41))) else (if n < 780075007 then (if n < 779616247 then 20201 else 359) else (if n < 788522947 then 73 else (if n < 788529151 then 37 else 1171)))))

private def factorGroup24 (n : ℕ) : ℕ :=
  (if n < 856010461 then (if n < 805304063 then (if n < 803111167 then (if n < 802226167 then 71 else 191) else (if n < 803207683 then 151 else (if n < 805175263 then 83 else 5059))) else (if n < 805306367 then (if n < 805305343 then 47 else 211) else (if n < 851838607 then 51349 else (if n < 853117123 then 293 else 251)))) else (if n < 881941441 then (if n < 880506943 then (if n < 878563327 then 131 else 137) else (if n < 880784383 then 1151 else (if n < 881054143 then 40961 else 4273))) else (if n < 883884031 then (if n < 883687423 then 991 else 677) else (if n < 897578911 then 349 else (if n < 1038880903 then 281 else 43)))))

private def factorGroup25 (n : ℕ) : ℕ :=
  (if n < 1177407103 then (if n < 1073545183 then (if n < 1039798303 then (if n < 1039793023 then 3343 else 79) else (if n < 1040183167 then 89 else (if n < 1040187391 then 2063 else 79))) else (if n < 1073733631 then (if n < 1073604607 then 1483 else 43) else (if n < 1162157071 then 8941 else (if n < 1162450447 then 79 else 109)))) else (if n < 1198537987 then (if n < 1177541863 then (if n < 1177541503 then 11909 else 163) else (if n < 1177548601 then 53 else (if n < 1178599423 then 223 else 877))) else (if n < 1201666567 then (if n < 1201405951 then 2269 else 107) else (if n < 1203045301 then 20789 else (if n < 1314295447 then 863 else 61)))))

private def factorGroup26 (n : ℕ) : ℕ :=
  (if n < 1558180963 then (if n < 1551763327 then (if n < 1318627327 then (if n < 1317637183 then 10589 else 1721) else (if n < 1318994023 then 37847 else (if n < 1550394367 then 5099 else 73))) else (if n < 1557643231 then (if n < 1551763453 then 47 else 293) else (if n < 1557984811 then 271 else (if n < 1558052863 then 47 else 227)))) else (if n < 1604190967 then (if n < 1559887871 then (if n < 1559570503 then 37 else 421) else (if n < 1559961631 then 73 else (if n < 1602028543 then 47 else 61))) else (if n < 1604386813 then (if n < 1604386687 then 2719 else 1693) else (if n < 1606216207 then 103 else (if n < 1610350591 then 1319 else 839)))))

private def factorGroup27 (n : ℕ) : ℕ :=
  (if n < 2331183103 then (if n < 2147090431 then (if n < 1761527293 then (if n < 1761281023 then 10837 else 31643) else (if n < 2079588673 then 43 else (if n < 2080358353 then 25463 else 607))) else (if n < 2280946687 then (if n < 2147213311 then 7247 else 71) else (if n < 2283943093 then 251 else (if n < 2326667263 then 1453 else 37)))) else (if n < 2360007301 then (if n < 2356907731 then (if n < 2331189247 then 3557 else 677) else (if n < 2357180863 then 47 else (if n < 2357194351 then 283 else 113))) else (if n < 2408579071 then (if n < 2360983543 then 107 else 2179) else (if n < 2409137407 then 41 else (if n < 2638030847 then 251 else 37)))))

private def factorGroup28 (n : ℕ) : ℕ :=
  (if n < 3204044863 then (if n < 3115975567 then (if n < 3108872191 then (if n < 3104260351 then 1129 else 101) else (if n < 3115286527 then 41 else (if n < 3115311103 then 2621 else 8053))) else (if n < 3120300031 then (if n < 3118441231 then 10463 else 139) else (if n < 3203861503 then 43 else (if n < 3204038743 then 83 else 3313)))) else (if n < 4160724991 then (if n < 3221225471 then (if n < 3209685013 then 109 else 3463) else (if n < 3517374463 then 431 else (if n < 3522557551 then 157 else 47))) else (if n < 4294418431 then (if n < 4160737663 then 67 else 43) else (if n < 4294436863 then 37 else (if n < 4294443007 then 21407 else 33601)))))

private def factorGroup29 (n : ℕ) : ℕ :=
  (if n < 4788238591 then (if n < 4656072703 then (if n < 4561893367 then (if n < 4294967293 then 59 else 9241) else (if n < 4648628287 then 47 else (if n < 4649801791 then 5237 else 47))) else (if n < 4710194407 then (if n < 4662357487 then 49529 else 443) else (if n < 4710203383 then 149 else (if n < 4714360603 then 2447 else 59)))) else (if n < 5257181791 then (if n < 4805694463 then (if n < 4794151951 then 641 else 47) else (if n < 4817121391 then 73 else (if n < 5107060261 then 257 else 1627))) else (if n < 6217760767 then (if n < 6216985381 then 1061 else 157) else (if n < 6232195063 then 43003 else (if n < 6236930047 then 389 else 24419)))))

private def factorGroup30 (n : ℕ) : ℕ :=
  (if n < 7055531533 then (if n < 6440353951 then (if n < 6408878173 then (if n < 6239854591 then 2311 else 467) else (if n < 6417547231 then 97 else (if n < 6425673343 then 2879 else 5179))) else (if n < 7028457727 then (if n < 6814913023 then 257 else 941) else (if n < 7033906573 then 733 else (if n < 7046901361 then 1163 else 43)))) else (if n < 8589867007 then (if n < 7070157823 then (if n < 7063858663 then 977 else 37) else (if n < 8319401983 then 49451 else (if n < 8588869633 then 353 else 1447))) else (if n < 9123786751 then (if n < 8589868927 then 43 else 761) else (if n < 9420406783 then 727 else (if n < 9610074367 then 733 else 773)))))

private def factorGroup31 (n : ℕ) : ℕ :=
  (if n < 12816210013 then (if n < 12417041407 then (if n < 10221534607 then (if n < 9634288723 then 113 else 647) else (if n < 10524643903 then 307 else (if n < 12414107647 then 1009 else 239))) else (if n < 12463902271 then (if n < 12435472381 then 199 else 1103) else (if n < 12465540433 then 1229 else (if n < 12477513343 then 139 else 59)))) else (if n < 12837197311 then (if n < 12835094527 then (if n < 12817756351 then 151 else 43) else (if n < 12835567543 then 22147 else (if n < 12836667391 then 41 else 21227))) else (if n < 12851346943 then (if n < 12849705151 then 2659 else 53) else (if n < 12880658761 then 569 else (if n < 12882280447 then 5003 else 8039)))))

private def factorGroup32 (n : ℕ) : ℕ :=
  (if n < 18857554783 then (if n < 17177673727 then (if n < 16638677023 then (if n < 14128381951 then 4201 else 19793) else (if n < 16642998271 then 233 else (if n < 17176690693 then 227 else 263))) else (if n < 17179738111 then (if n < 17179737823 then 73 else 59) else (if n < 18594513151 then 61 else (if n < 18649429951 then 41 else 47533)))) else (if n < 24806309887 then (if n < 19251083647 then (if n < 18857590783 then 271 else 163) else (if n < 21082194943 then 131 else (if n < 21099953113 then 73 else 443))) else (if n < 24930942961 then (if n < 24927756991 then 89 else 359) else (if n < 24953128063 then 523 else (if n < 24962209807 then 863 else 137)))))

private def factorGroup33 (n : ℕ) : ℕ :=
  (if n < 34359670783 then (if n < 25764511753 then (if n < 25670188927 then (if n < 25670187007 then 37 else 503) else (if n < 25671135103 then 461 else (if n < 25702694911 then 348731 else 29959))) else (if n < 28187605447 then (if n < 28113803407 then 569 else 5851) else (if n < 33277607863 then 317 else (if n < 34355412991 then 26597 else 131)))) else (if n < 37775734783 then (if n < 37298974567 then (if n < 37298827141 then 33773 else 1303) else (if n < 37299027967 then 41 else (if n < 37714893823 then 136943 else 126079))) else (if n < 38536971133 then (if n < 38352848383 then 347 else 149) else (if n < 42207809023 then 43 else (if n < 49656426493 then 193 else 8647)))))

private def factorGroup34 (n : ℕ) : ℕ :=
  (if n < 51522782473 then (if n < 51264840061 then (if n < 49861885951 then (if n < 49855609087 then 4003 else 61) else (if n < 49895440381 then 67 else (if n < 49924800511 then 5641 else 145637))) else (if n < 51348715783 then (if n < 51270780163 then 139 else 1181) else (if n < 51370784767 then 43 else (if n < 51398820607 then 613 else 136751)))) else (if n < 66555215743 then (if n < 56277991423 then (if n < 51529056223 then 131 else 223) else (if n < 56368479247 then 199 else (if n < 56444252287 then 10691 else 101561))) else (if n < 68710301761 then (if n < 66571993087 then 67 else 263) else (if n < 68719345663 then 151 else (if n < 72989745151 then 20897 else 20389)))))

private def factorGroup35 (n : ℕ) : ℕ :=
  (if n < 99689166463 then (if n < 81712964191 then (if n < 75421083391 then (if n < 75363254143 then 2897 else 14923) else (if n < 75430214767 then 131 else (if n < 75529453567 then 67 else 193))) else (if n < 84100973023 then (if n < 84090864061 then 3331 else 147481) else (if n < 84122437891 then 32831 else (if n < 99484172287 then 167 else 173)))) else (if n < 102710116351 then (if n < 99837673471 then (if n < 99790880767 then 577 else 4549) else (if n < 99848839231 then 359 else (if n < 102679972831 then 124577 else 47))) else (if n < 102810712063 then (if n < 102741569407 then 43 else 73) else (if n < 102810779647 then 41 else (if n < 108914385343 then 77617 else 41)))))

private def factorGroup36 (n : ℕ) : ℕ :=
  (if n < 137421651967 then (if n < 112555386253 then (if n < 112455213631 then (if n < 109600538623 then 36833 else 53) else (if n < 112456105471 then 4337 else (if n < 112542397873 then 83 else 37))) else (if n < 113122525183 then (if n < 112556244991 then 83 else 12829) else (if n < 133110169921 then 23311 else (if n < 133127542783 then 43 else 101)))) else (if n < 154008669181 then (if n < 137438953471 then (if n < 137437642753 then 28627 else 89) else (if n < 149196111871 then 223 else (if n < 153412859407 then 151 else 311))) else (if n < 168800018047 then (if n < 163544553727 then 73 else 223) else (if n < 199422436351 then 797 else (if n < 199447543807 then 1381 else 227)))))

private def factorGroup37 (n : ℕ) : ℕ :=
  (if n < 274841993473 then (if n < 205360924903 then (if n < 205059458047 then (if n < 199699202047 then 113 else 37) else (if n < 205084101631 then 3191 else (if n < 205084284991 then 56957 else 73))) else (if n < 205483138807 then (if n < 205361496061 then 71 else 16189) else (if n < 225083627473 then 229 else (if n < 274827567103 then 6547 else 677)))) else (if n < 326676153343 then (if n < 301684333567 then (if n < 274875736063 then 4507 else 79) else (if n < 301720589311 then 2113 else (if n < 301720876543 then 251 else 367))) else (if n < 397251411967 then (if n < 327089107447 then 8167 else 43) else (if n < 398894326783 then 229 else (if n < 410719891327 then 977 else 787)))))

private def factorGroup38 (n : ℕ) : ℕ :=
  (if n < 672726912511 then (if n < 450221545021 then (if n < 412229304961 then (if n < 411243118591 then 107 else 59) else (if n < 412232974333 then 109 else (if n < 445255140103 then 1433 else 137))) else (if n < 596784447487 then (if n < 549751611391 then 79 else 18583) else (if n < 603438301183 then 71707 else (if n < 655061227063 then 344263 else 881)))) else (if n < 824458609927 then (if n < 797790174847 then (if n < 795870232447 then 6317 else 47) else (if n < 798698537023 then 773713 else (if n < 821446049791 then 3919 else 233))) else (if n < 1191954612223 then (if n < 824463327553 then 1777 else 71) else (if n < 1193563516927 then 233 else (if n < 1225751527423 then 286873 else 163)))))

private def factorGroup39 (n : ℕ) : ℕ :=
  (if n < 2199006478303 then (if n < 1648722224647 then (if n < 1597581427711 then (if n < 1345453824991 then 579263 else 41) else (if n < 1642879565311 then 179 else (if n < 1644972474367 then 80701 else 571))) else (if n < 1648929800191 then (if n < 1648929800173 then 127 else 131) else (if n < 1800886180063 then 137 else (if n < 2198746431487 then 137 else 61)))) else (if n < 3194794148023 then (if n < 2387127033847 then (if n < 2199023255551 then 26627 else 13367) else (if n < 2616712859647 then 23627 else (if n < 2690907650047 then 73 else 577))) else (if n < 3285774798463 then (if n < 3281355014143 then 211 else 3209) else (if n < 3285784199167 then 41 else (if n < 3297859600351 then 59 else 83)))))

private def factorGroup40 (n : ℕ) : ℕ :=
  (if n < 7203599679487 then (if n < 4827529428991 then (if n < 4398012956671 then (if n < 4397492864521 then 809 else 168943) else (if n < 4767804808057 then 311 else (if n < 4774254067711 then 281 else 641))) else (if n < 6355222463521 then (if n < 5233425719167 then 39839 else 503) else (if n < 6356022591487 then 2897 else (if n < 6595719200767 then 20611 else 89)))) else (if n < 35180043567103 then (if n < 9548508135391 then (if n < 8796093022207 then 239 else 431) else (if n < 10763630599933 then 37 else (if n < 28814178881023 then 113 else 37))) else (if n < 140719771664701 then (if n < 51122995724221 then 149 else 1348483) else (if n < 140737488355327 then 27827 else (if n < 408983965793791 then 2351 else 73)))))

private def factorGroup41 (n : ℕ) : ℕ :=
  (if n < 562949953421311 then 271 else 127)

def witness (n : ℕ) : ℕ :=
  if n%3==0 then 3 else if n%5==0 then 5 else if n%7==0 then 7 else if n%11==0 then 11 else if n%13==0 then 13 else if n%17==0 then 17 else if n%19==0 then 19 else if n%23==0 then 23 else if n%29==0 then 29 else if n%31==0 then 31 else (if n < 387940831 then (if n < 18802127 then (if n < 1726463 then (if n < 190447 then (if n < 47603 then factorGroup0 n else factorGroup1 n) else (if n < 431231 then factorGroup2 n else (if n < 876541 then factorGroup3 n else factorGroup4 n))) else (if n < 6072007 then (if n < 3145213 then factorGroup5 n else factorGroup6 n) else (if n < 12144163 then factorGroup7 n else (if n < 13809463 then factorGroup8 n else factorGroup9 n)))) else (if n < 65011327 then (if n < 28045981 then (if n < 25069567 then factorGroup10 n else factorGroup11 n) else (if n < 41286767 then factorGroup12 n else (if n < 50325503 then factorGroup13 n else factorGroup14 n))) else (if n < 150208511 then (if n < 97479167 then factorGroup15 n else (if n < 129972223 then factorGroup16 n else factorGroup17 n)) else (if n < 200556541 then factorGroup18 n else (if n < 289938763 then factorGroup19 n else factorGroup20 n))))) else (if n < 9611376703 then (if n < 1317557503 then (if n < 590077951 then (if n < 402653183 then factorGroup21 n else factorGroup22 n) else (if n < 802225663 then factorGroup23 n else (if n < 1039007743 then factorGroup24 n else factorGroup25 n))) else (if n < 3054641593 then (if n < 1761001663 then factorGroup26 n else factorGroup27 n) else (if n < 4294959103 then factorGroup28 n else (if n < 6238274113 then factorGroup29 n else factorGroup30 n)))) else (if n < 109038608383 then (if n < 25630891267 then (if n < 13629417727 then factorGroup31 n else factorGroup32 n) else (if n < 49844583421 then factorGroup33 n else (if n < 74497163263 then factorGroup34 n else factorGroup35 n))) else (if n < 1308356429791 then (if n < 199581761527 then factorGroup36 n else (if n < 411239718913 then factorGroup37 n else factorGroup38 n)) else (if n < 3601772360191 then factorGroup39 n else (if n < 562879086658807 then factorGroup40 n else factorGroup41 n))))))

def savedStates : List State → Prop
  | [] => True
  | s::ss => Closed witness s ∧ savedStates ss

theorem saved_mem (front : List State) (saved : savedStates front) (t : State) (hm : t∈front) :
    Closed witness t := by
  induction front with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with eq|hr
    · subst t; exact @saved.1
    · exact @ih saved.2 hr



theorem replay (front : List State) (saved : savedStates front) (s : State)
    (completed : walk witness (fun t => front.contains t) 30 s = true) : Closed witness s :=
  runClosed witness _ (fun t ht => saved_mem front saved t (List.contains_iff_mem.mp ht)) 30 s completed


set_option maxRecDepth 48000
set_option maxHeartbeats 60000000

private def state0 : State := ⟨3061,[3061,1151,751,191,31],296337028798962023,299617188480811008⟩
private def state1 : State := ⟨4603,[4603,3061,991,751,191],1351762989469567592142179,1368402035479528649785344⟩
private def state2 : State := ⟨1531,[1531,1151,991,751,191],95939234086825013,97067358253744128⟩
private def state3 : State := ⟨4583,[4583,3061,991,751,3],1169321971814745581969,1182688915329921318912⟩
private def state4 : State := ⟨3061,[3061,991,751,191,3,3],255143349730470343,258003690080698368⟩
private def state5 : State := ⟨751,[751,383,191,3,3,31],54937903,55443456⟩
private def state6 : State := ⟨6121,[6121,6007,2971,191,3],20896910156444447874743016443,21152379770543448957986537472⟩
private def state7 : State := ⟨3061,[3061,2971,751,191,3],568331940254869778069,575090225189876662272⟩
private def state8 : State := ⟨3061,[3061,751,743,191,3],191293147174308239,193502767560523776⟩
private def state9 : State := ⟨743,[743,383,191,3,47],54352679,54853632⟩
private def state10 : State := ⟨72031,[72031,16381,12241,7927,4583],11327210701811798355458531445576503049161776581709,11473392647508162969501782103062581729117253664768⟩
private def state11 : State := ⟨12241,[12241,8191,7927,4583,2251],9599820767308442273975050618557782562319,9722981547522852275016247495333282578432⟩
private def state12 : State := ⟨24571,[24571,24481,16381,7927,2251,191],126790343628160901667586358910215672417615159513395369,128428195787283500786812834147495789597630050689089536⟩
private def state13 : State := ⟨8191,[8191,7927,6143,6121,2251,191],1051179504996163062727418610663802039,1064519654748715127307911463841038336⟩
private def state14 : State := ⟨6121,[6121,2251,991,191,3],2635424538512706963738689,2667773119648445805625344⟩
private def state15 : State := ⟨2251,[2251,1531,991,191,3],140658141959896469,142314902856400896⟩
private def state16 : State := ⟨6143,[6143,6121,991,563,191],7192098151969595236893277,7278329505825955164192768⟩
private def state17 : State := ⟨3061,[3061,991,563,191,3],191272577760658859,193502767560523776⟩
private def state18 : State := ⟨524287,[524287,144061,131071,8191,3061,2971,191],5601760207417654402319340586666564286054217866239,5674274429965398815454993441195872114396589195264⟩
private def state19 : State := ⟨131071,[131071,72031,8191,3061,2971,191],74166707520323450721829734609367190677,75126123309390618014045263394865414144⟩
private def state20 : State := ⟨95071,[95071,72031,8191,3061,191],53796057485368012631131788870514058677,54492117273486212431574335338414342144⟩
private def state21 : State := ⟨72031,[72031,8191,3061,2971,191],565851389859873280297165159412587,573166834330677932846414668234752⟩
private def state22 : State := ⟨95071,[95071,8191,3061,2251,191],746845906420402502132856532194667,756498740469322140598266539016192⟩
private def state23 : State := ⟨783421,[783421,524221,380383,144061,131071,191],51374315781896816023532508928165309451699559579381506336844484622819075995405987,52039502738650328971207554313785498747937180788436715993312747286151512176197632⟩
private def state24 : State := ⟨391711,[391711,380383,262111,144061,131071,191],125093984945199126321696352907154163625224091955925517566428136517707,126713279690991680247878002892642837039293036806101846250678279733248⟩
private def state25 : State := ⟨262111,[262111,144061,131071,12241,11887,191],839555789083767799772336095634317856755180993150672958539,850419117345926398662070734197387024427089030697090809856⟩
private def state26 : State := ⟨524287,[524287,391711,380383,144061,131071,8191,191],250218991514906334880349225239051909246761347289111566581905789571819,253457499018093967669543791892694450256595911980365358194495535972352⟩
private def state27 : State := ⟨144061,[144061,131071,12241,11887,8191,191],3203054389490589100695263058911369064080412470864149,3244487537182297638650923018394377305987856453337088⟩
private def state28 : State := ⟨131071,[131071,72031,12241,11887,8191,191],22234014684686272486622077168084138414146871609,22521466710043575950985846499384829489996365824⟩
private def state29 : State := ⟨131071,[131071,97927,72031,11887,8191,191],2177310356027272605797440150838975422482160696054543,2205482191981147305728141975991757582296364112412672⟩
private def state30 : State := ⟨97927,[97927,72031,11887,8191,191],16611686460218298523681364686612411765242965233,16826493774270227857422958190855084093447602176⟩
private def state31 : State := ⟨144061,[144061,12241,11887,8191,191],24437552086202051565146089210514675741242627819,24753475472887402638633140704302805374052859904⟩
private def state32 : State := ⟨12241,[12241,11887,8191,2251,191],2355004987337939401790164614919334809,2385400307548525486029062573974880256⟩
private def state33 : State := ⟨16381,[16381,12241,2251,743,191],3245338327381407027906510183981965467,3287149044268164915219389559796137984⟩
private def state34 : State := ⟨8191,[8191,6121,2251,743,191],16184626094302203810098704327,16390798047120051029762113536⟩
private def state35 : State := ⟨2251,[2251,1531,743,191],105458122579417837,106736177142300672⟩
private def state36 : State := ⟨24481,[24481,16381,9007,2971,191],944488016972777863318094639889525612734646469,956698484736279961545920219772420547877535744⟩
private def state37 : State := ⟨16381,[16381,12241,9007,2971,191],38580450838314524052044223679160394294949,39077627838259944512128103086856488353792⟩
private def state38 : State := ⟨144103,[144103,131071,23767,12241,8191,191],19044384376789732364400281483145319933182965425313129467,19290790759412475302072269500078423810183754695737081856⟩
private def state39 : State := ⟨97927,[97927,23767,18013,8191,191],98739233904546037898781054958315863951842097982693,100016338876329435941444536722960752278673226203136⟩
private def state40 : State := ⟨23767,[23767,18013,12241,8191,191],1008294279458637943557762976077239821007915059,1021325247899777754487424809277844459997888512⟩
private def state41 : State := ⟨380287,[380287,262111,144103,131071,24481,191],1955322748068872654773042933086737079819365467219687002697458185917,1980632088880911145394496038845662970043415003155629892836591140864⟩
private def state42 : State := ⟨131071,[131071,24481,18013,8191,2971,191],136128388655322978962736477845208759459861968689627,137888564132428599668851168770530878940910647771136⟩
private def state43 : State := ⟨131071,[131071,95071,24481,18013,8191,191],12941862037850210932966319685221841970608537225291528517,13109341569198251827717018317351911722670257104897441792⟩
private def state44 : State := ⟨48676351,[48676351,16777183,524221,144103,24481,191],837083886816399012671365319088972570088025733031144586775733466786592174878661448507081,847922470548857266320850902892848751787117733459678702888669399792245424686941071212544⟩
private def state45 : State := ⟨524221,[524221,144103,95071,24481,191],1955072365644571249616376243811607223782590042580740248523207911511,1980382756991060261651980404807569758381078910416127421727339708416⟩
private def state46 : State := ⟨95071,[95071,24481,18013,8191,191],98739324777030852995447655737896574914424527357627,100016338876329435941444536722960752278673226203136⟩
private def state47 : State := ⟨18013,[18013,12241,8191,2971,191],42424129232071272922866284178787386755077,42970601140179138105327533207583492931584⟩
private def state48 : State := ⟨9007,[9007,8191,6121,2971,191],192402180721648081124330465461369,194853807184163166641812005715968⟩
private def state49 : State := ⟨3061,[3061,2971,563,191],426059763466699980097,431317668892407496704⟩
private def state50 : State := ⟨6121,[6121,743,563,191],877789233315271147147,888467957254144917504⟩
private def state51 : State := ⟨1531,[1531,563,191,3,31],63054447809,63704530944⟩
private def state52 : State := ⟨563,[563,383,191,3,31],41185139,41582592⟩
private def state53 : State := ⟨383,[383,191,3,3,31,47],73153,73728⟩
private def state54 : State := ⟨131071,[131071,24571,8191,7927,383,281,191],26167839045663939101061210350533,26506260302871901177117327491072⟩
private def state55 : State := ⟨131071,[131071,98047,24571,8191,7927,281,191],2565678114910212237041748491238709051,2598885810175984166613999725844627456⟩
private def state56 : State := ⟨24571,[24571,8191,7927,383,281,191],199646291289941627828132923,202226717398619851509989376⟩
private def state57 : State := ⟨8191,[8191,7927,6143,383,281,191],8125281481825795768513,8229965708880833937408⟩
private def state58 : State := ⟨8191,[8191,7927,4583,383,281],6061885891454927886553,6140325978110309695488⟩
private def state59 : State := ⟨991,[991,383,281,191,3],20370989063,20624965632⟩
private def state60 : State := ⟨524287,[524287,190207,131071,8191,383,281,191],1635183133180148764173757932751,1656353628920633603817109192704⟩
private def state61 : State := ⟨429367,[429367,262111,131071,743,383],1845375386411247236849083799143,1869265305185110778856043708416⟩
private def state62 : State := ⟨262111,[262111,131071,743,383,281,191],4297897571101754994792529,4353527289376736922304512⟩
private def state63 : State := ⟨524287,[524287,429367,131071,8191,743,383],3691208401079670750429762954631,3738987029685368697445662326784⟩
private def state64 : State := ⟨131071,[131071,8191,743,383,281,191],16397242279422668239,16609416163230744576⟩
private def state65 : State := ⟨190207,[190207,8191,383,281,191],23795273265956218063,24103117596250865664⟩
private def state66 : State := ⟨8191,[8191,743,383,281,191],125101985026609,126719788843008⟩
private def state67 : State := ⟨524287,[524287,524221,131071,48991,1487,281,191],177318159421651395708761145272130961644382087,179614073207096865879027923057118732632457216⟩
private def state68 : State := ⟨131071,[131071,48991,8191,1487,281,191],2461412849644009613359390771,2493264175073817955651289088⟩
private def state69 : State := ⟨8191,[8191,1531,1487,281,191],383320058957769811,388269433014976512⟩
private def state70 : State := ⟨524287,[524287,131071,24571,8191,3967,1123,383,191],7780300894432261825752589733421228823,7880994733945229130457972795508785152⟩
private def state71 : State := ⟨67108351,[67108351,16777183,1568767,786271,262111,3967,1123,191],2832095882397258559276922476112220482790438144481534657378347326920393,2868765934546886784016973474624131935606542518040977879104020463747072⟩
private def state72 : State := ⟨50200543,[50200543,16777183,786271,262111,131071,3967,1123,191],2118555276740543384639255935073385981005585281940328011840314661494249,2145986397086939492480199389484361330989343984557792505811915331600384⟩
private def state73 : State := ⟨12123151,[12123151,1568767,786271,524287,262111,131071,1123],30494945256395666683821032684888617085609832918324327660029671,30889794858057406633985208010814519309850144844505106358468608⟩
private def state74 : State := ⟨786271,[786271,524287,262111,131071,3967,1123,383,191],1603444374887397864287151985266686707640802328663,1624204658574571039420496917230831753740867862528⟩
private def state75 : State := ⟨524287,[524287,262111,131071,24571,3967,1123,383,191],2039302447740534579409837047616771708025353,2065703291703851897842600165376398693761024⟩
private def state76 : State := ⟨67108351,[67108351,50200573,524287,524221,24571,3967,1123,191],90398241859125773085031975704252968083752683396548535943213029742768913,91568720538548715116602303848343680886230444372126249625353684120502272⟩
private def state77 : State := ⟨67108351,[67108351,16777183,524221,24571,3967,1123,383,191],1203626287131281364635423422720617773348788434330873234985193029,1219210869983411872789648140330627349195092178653553632586235904⟩
private def state78 : State := ⟨524287,[524287,524221,131071,24571,3967,1123,383,191],1069045168456990777752804186938711681552758575013,1082887110983576649590843543893946476040791523328⟩
private def state79 : State := ⟨786271,[786271,524221,131071,3967,1123,383,191],1603242524891608214230898536237762470872192210629,1624000195555265005926307172669565360278215852032⟩
private def state80 : State := ⟨131071,[131071,24571,8191,3967,1123,383,191],14839774578488999013426977463529,15031804530992944966236062613504⟩
private def state81 : State := ⟨98047,[98047,24571,8191,3967,1123,191],11100818473171875443610522994153,11244494405020113129039867150336⟩
private def state82 : State := ⟨786271,[786271,524287,143743,8191,3967,383,191],6708860210737935521926316520262740609921289,6795691373922616144847320001691726945189888⟩
private def state83 : State := ⟨524287,[524287,262111,143743,24571,3967,383,191],2236463075322288393680586908893482277747849,2265414840413501641872304673552437239349248⟩
private def state84 : State := ⟨524221,[524221,143743,24571,3967,383,191],2236181537609220415580838262186646194018267,2265129658644192996417204476507197865459712⟩
private def state85 : State := ⟨143743,[143743,24571,8191,3967,383,191],16274490293319988290217012318057,16485074695610426950276463198208⟩
private def state86 : State := ⟨126943,[126943,24571,8191,1123,383,191],14372405065324358567199920654857,14558390765246340986586538180608⟩
private def state87 : State := ⟨8191,[8191,6143,3967,1123,383,191],4607844972091639493269,4667245941867839225856⟩
private def state88 : State := ⟨524287,[524287,131071,24571,7933,1123,383,191],7535237088942880364265082939229716549,7632789577529473623175482929634607104⟩
private def state89 : State := ⟨524287,[524287,143743,24571,7933,383,191],8263747014029926163686519649149675717,8370725288638280155103581376933265408⟩
private def state90 : State := ⟨24571,[24571,7933,1123,383,191],109653177076533845166112837,111071706888170936482136064⟩
private def state91 : State := ⟨8191,[8191,4583,3967,1123,383],3437693880367244635789,3482203026940458172416⟩
private def state92 : State := ⟨26947,[26947,8191,3967,383,191],136174037252957369249069137,137932632528665467605221376⟩
private def state93 : State := ⟨131071,[131071,16381,6737,3967,383,191],10850029383817571177641358962321,10990497056140729867305429762048⟩
private def state94 : State := ⟨8191,[8191,6737,3967,383,191],5053402503171312919771,5118473821013265088512⟩
private def state95 : State := ⟨98047,[98047,63463,36671,8191,1123],1357789541337579455729644552269360409,1375315863568935416494753697438367744⟩
private def state96 : State := ⟨131071,[131071,16381,7933,1123,383,191,3],12776203518157160776640774921789,12941318439213498184505977995264⟩
private def state97 : State := ⟨524287,[524287,143743,131071,98047,16381,7933,191,3],94404332311784365837292508723499625662002344003,95626201864501335572496299906126862736146038784⟩
private def state98 : State := ⟨524287,[524287,393143,143743,131071,98047,7933,191],37114402418051840938370688757082813331636587528371429,37594867505817513072313485330294339323539398271696896⟩
private def state99 : State := ⟨98047,[98047,16381,7933,1123,191,3],9557174556879516770813513734973,9680712816833534774737870258176⟩
private def state100 : State := ⟨9199543,[9199543,4194271,63463,16381,383,191,3],5171400572707445276596439478466668114186353781536196197649179,5238359193719191894694324827993456425588882091313754179371008⟩
private def state101 : State := ⟨4194271,[4194271,1149943,63463,16381,383,191,3],562136681431615165731215069973222377914463118606673853,569415092065344966521636814606621417929941102658322432⟩
private def state102 : State := ⟨143743,[143743,131071,63463,16381,383,191,3],116549153593289025160132739786847919914101,118058073208022225789646123027568760193024⟩
private def state103 : State := ⟨143743,[143743,63463,16381,383,191,3],889206259151826301471208274804097931,900711618103196913067978843899297792⟩
private def state104 : State := ⟨63463,[63463,16381,1123,383,191,3],6186083907750821267617958960117,6266081492814982977153681850368⟩
private def state105 : State := ⟨8191,[8191,7933,1123,383,191,3],5950518340160015643839,6027006722457590562816⟩
private def state106 : State := ⟨3967,[3967,1123,383,191,3],91575736011413,92729845481472⟩
private def state107 : State := ⟨131071,[131071,8191,2297,1123,191,31],56927583814645268943763,57663070830173626564608⟩
private def state108 : State := ⟨1048447,[1048447,524287,143743,131071,63487,2297,191],285568192114902625869092439670471820030986387,289265042191584579498350289607643648306970624⟩
private def state109 : State := ⟨63487,[63487,8191,2297,1123,191],27574074460715064273811,27930549933365350367232⟩
private def state110 : State := ⟨2297,[2297,1123,191,31],53024821179283,53702919585792⟩
private def state111 : State := ⟨16381,[16381,7933,4583,1531,281],609032544072719568717001076509,616887060058453672811921670144⟩
private def state112 : State := ⟨3967,[3967,1531,281,191,3],124846350697661,126389789392896⟩
private def state113 : State := ⟨524287,[524287,131071,48991,8191,7933,3371,191],92066363937889231061627059686061255462051,93258131293654619032363912395087918661632⟩
private def state114 : State := ⟨131071,[131071,63463,8191,3371,1531,191],227476321116533941117136085193593589,230419411697413263496503237267161088⟩
private def state115 : State := ⟨8191,[8191,7933,3371,1531,191],27346955569086536863640893,27700122896415086226702336⟩
private def state116 : State := ⟨16381,[16381,3967,3061,281,191,3],51276280915909741462083491,51936662948683784166309888⟩
private def state117 : State := ⟨524287,[524287,391711,3967,281,191,3],5880487296810112790135729882711629817,5956616920477114701864992363551653888⟩
private def state118 : State := ⟨391711,[391711,3967,281,191,3],11216160798971007845198774493191,11361345139459828761796936728576⟩
private def state119 : State := ⟨12241,[12241,3967,281,191,3],28633765196716476803558681,29004332620547312213557248⟩
private def state120 : State := ⟨6121,[6121,3967,281,191,3],2339168793130992304841,2369247886011053113344⟩
private def state121 : State := ⟨524287,[524287,8191,7933,3061,281,191,3],13019150618306273960306546386781,13187705310023781106758218416128⟩
private def state122 : State := ⟨8191,[8191,7933,3061,281,191,3],24832106495690860082944163,25153551693008005345837056⟩
private def state123 : State := ⟨3967,[3967,3061,281,191,3],382154679485540321,387005535121047552⟩
private def state124 : State := ⟨63487,[63487,12241,4583,281],2100152935047736896052072069903,2127293771721422066991142797312⟩
private def state125 : State := ⟨73327,[73327,12241,281,31],2425660596157408656525119924863,2457002861844575940781352681472⟩
private def state126 : State := ⟨34843,[34843,12241,4583],1152608072768728978675041301867,1167518652058046095360373293056⟩
private def state127 : State := ⟨4583,[4583,3061,281,31],441496066569758329,447085023436210176⟩
private def state128 : State := ⟨1048573,[1048573,1048447,131071,24481,11903,281,191],1301546313824387362959224144801336319377035952506367874133,1318398782568658614321992776376691845829360112438232481792⟩
private def state129 : State := ⟨1048447,[1048447,524287,131071,24481,11903,281,191],1241254842366136990900227399333509750276839049361721,1257325455874986995979294524160137334922819097591808⟩
private def state130 : State := ⟨24481,[24481,11903,8191,281,191],17228155074128701429043807418245959,17451026134210296978120094815092736⟩
private def state131 : State := ⟨262111,[262111,253951,131071,24481,13487,191],170309739131013227686276547526979373063016326892841,172513893115659836850674688129393843317046956261376⟩
private def state132 : State := ⟨24481,[24481,13487,8191,191,31],19520803787681575751786426165662711,19773138482714086495369946141294592⟩
private def state133 : State := ⟨36671,[36671,16381,12241,281,31],35515370384292018431757796536637963,35973498393125508440205317476712448⟩
private def state134 : State := ⟨146683,[146683,131071,34843,16381,12241],23791306155922730493170202647337607633804007173837,24099240204675108851813052268851687252875097931776⟩
private def state135 : State := ⟨146683,[146683,34843,16381,12241],181514645924138295222972302395935085822218547,183862611424828406157020967627347467444420608⟩
private def state136 : State := ⟨36671,[36671,34843,16381,12241],1237462050299886798217736904726076544809,1253460578010065216090514082158568538112⟩
private def state137 : State := ⟨63487,[63487,24481,16381,281,191,3],1505246252019927115901592919918515518891,1524707787363376453843004764057862406144⟩
private def state138 : State := ⟨4194271,[4194271,524287,507901,53951,24481,16381,191],47553603561872278840254885445015229361917481967861890799758006614431,48169320108036306719683779804877468937887873692339400168757702688768⟩
private def state139 : State := ⟨34843,[34843,24481,16381,191,3],826110781091094562656279271484254039799,836802516111540592831805349023944015872⟩
private def state140 : State := ⟨24481,[24481,16381,281,191,3,31],23709519303478304470231589457975893,24015684654791085777517086127423488⟩
private def state141 : State := ⟨16381,[16381,12241,281,191,3,31],968486552978975714645300006453,980952726688631883731602243584⟩
private def state142 : State := ⟨24481,[24481,8191,281,191,3,31],1447379238354087324963774461753,1465980017994816614425411190784⟩
private def state143 : State := ⟨12241,[12241,8191,281,191,3,31],59122553750013779051663513,59879912506936386505408512⟩
private def state144 : State := ⟨783487,[783487,524287,131071,24571,8191,281,191,31],39250675116483117687574614608565259405243460371,39758746958537031723591187383341120034925707264⟩
private def state145 : State := ⟨524287,[524287,253951,131071,24571,8191,6121,281,191],12722289197531042914403507594203549249982427283,12887004405446409236988223455080670176326189056⟩
private def state146 : State := ⟨783487,[783487,253951,131071,24571,8191,281,191],19012007157350848332835376338646115946458680083,19258143058041374741114481388805855016917139456⟩
private def state147 : State := ⟨786271,[786271,253951,131071,8191,6121,281,191],19079563387289653650292607521456795366531943539,19326573806532209555788430085131051446686449664⟩
private def state148 : State := ⟨253951,[253951,131071,24571,8191,6121,281,191],24265887190662829546419246699238297440109,24580010233776873086906859312211361267712⟩
private def state149 : State := ⟨262111,[262111,131071,24571,6121,281,191,31],25045603118049643101391588029123923041549,25369816510189814447436250582954039836672⟩
private def state150 : State := ⟨1048447,[1048447,524287,429367,131071,24571,6121,31],22552281315295395398035533746974096906132702682173717,22844250260184089754949245815335021815460650383572992⟩
private def state151 : State := ⟨1048447,[1048447,786271,524287,429367,131071,6121,31],17732204782058625835008797154767070148481866270615410639307,17961794340575464619803453405715098272885876498392703565824⟩
private def state152 : State := ⟨524287,[524287,429367,131071,24571,8191,6121,31],21510177734587819315650227190286296690374146411,21788634496116249689969598697632139901512187904⟩
private def state153 : State := ⟨759001,[759001,524287,131071,24571,8191,281,191],14430142137421841398049752198242916688946245535762433,14616969097339519511255373603066421569550142681382912⟩
private def state154 : State := ⟨524287,[524287,379501,131071,24571,8191,281,191],19012019928065761966123565315780765359922115433,19258143058041374741114481388805855016917139456⟩
private def state155 : State := ⟨379501,[379501,131071,24571,8191,281,191],36262619382257736633034130763838823697559,36731992832262753946522677209483823808512⟩
private def state156 : State := ⟨131071,[131071,24571,8191,6121,281,191,31],95553422473874210168179084544807059,96789984854527127515856773375328256⟩
private def state157 : State := ⟨429367,[429367,262111,253951,24571,6121],20835478148290852807886527586861537107993003723,21105163039735161733729440578084757217147355136⟩
private def state158 : State := ⟨262111,[262111,253951,24571,6121,281,191],48526035182701168948443936275637245312269,49154019488492765491907735504473452183552⟩
private def state159 : State := ⟨429367,[429367,253951,24571,8191,6121],79491048251659994459929295553645352953493,80519636795473544644005007699322263830528⟩
private def state160 : State := ⟨253951,[253951,24571,8191,6121,281,191],185135439499682077243778156108050579,187530595655646309561972498414698496⟩
private def state161 : State := ⟨379501,[379501,262111,24571,281,191],72516662182351226485044052831217873657719,73455017892837943744132629155977050980352⟩
private def state162 : State := ⟨262111,[262111,24571,6121,281,191,31],191084245317802130916767156954047219,193556339341658130244722370780594176⟩
private def state163 : State := ⟨379501,[379501,24571,8191,281,191],276663940782154226587377305153991529,280242865236379653522664468456144896⟩
private def state164 : State := ⟨24571,[24571,8191,6121,281,191,31],729020320848045793258455986029,738448981128899593474249064448⟩
private def state165 : State := ⟨131071,[131071,34843,8191,6143,6121,191],135499894153970090956406489064128947,137251759411978806412278748636250112⟩
private def state166 : State := ⟨34843,[34843,24571,12241,191],37960781703842614290258593468137297,38451291568077481757748396306726912⟩
private def state167 : State := ⟨524287,[524287,253951,131071,24571,24481,281,191],465451452001181307202141092649623497590079746079773,471477858346968936411964733360744942524165408161792⟩
private def state168 : State := ⟨253951,[253951,131071,24571,24481,281,191],887779883920793968193262645554102042564625379,899272648519456742118768183442582974479990784⟩
private def state169 : State := ⟨24571,[24571,24481,281,191,31],26671581003121747278931797683708899,27016545751626475387245902834958336⟩
private def state170 : State := ⟨6143,[6143,6121,281,191,31],3622262136678519215689,3668512855759049981952⟩
private def state171 : State := ⟨6121,[6121,281,191,3,31],589656867439120823,597088680950366208⟩
private def state172 : State := ⟨3061,[3061,281,191,3,31],96333420591263,97531636875264⟩
private def state173 : State := ⟨383,[383,281,191,3,31],20555993,20791296⟩
private def state174 : State := ⟨191,[191,3,3,3,31,47],191,192⟩
private def state175 : State := ⟨383,[383,3,3,3,31,47],383,384⟩
private def state176 : State := ⟨8191,[8191,1531,107,31,47],513918993001,520479571968⟩
private def state177 : State := ⟨109567,[109567,48991,3967,47],1336029408149738212489,1353300717196051218432⟩
private def state178 : State := ⟨40231,[40231,3967,1531],10013381681656447,10142780598779904⟩
private def state179 : State := ⟨3967,[3967,1531,107,47],248897160937,252107292672⟩
private def state180 : State := ⟨8191,[8191,5827,1531,107],2994605972216827,3033354945429504⟩
private def state181 : State := ⟨751,[751,107,3,31],80357,81216⟩
private def state182 : State := ⟨281,[281,107,31],30067,30456⟩
private def state183 : State := ⟨72031,[72031,16381,7927,107],10295488564606192175429786887,10428669346074606883666132992⟩
private def state184 : State := ⟨991,[991,563,107],59698831,60424704⟩
private def state185 : State := ⟨3967,[3967,751,641],204335556379,206894186496⟩
private def state186 : State := ⟨107,[107,3,31,47],107,108⟩
private def state187 : State := ⟨281,[281,3,3,3,31],281,282⟩
private def state188 : State := ⟨106,[3,3,3,3,31,47],1,1⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 60000000 in
theorem finiteRoot : Closed witness ⟨106,[3,3,3,3,31,47],1,1⟩ := by
  have block0 : Closed witness state0 := replay [] True.intro state0 (by decide +kernel)
  have block1 : Closed witness state1 := replay [] True.intro state1 (by decide +kernel)
  have block2 : Closed witness state2 := replay [state1] ⟨block1,True.intro⟩ state2 (by decide +kernel)
  have block3 : Closed witness state3 := replay [] True.intro state3 (by decide +kernel)
  have block4 : Closed witness state4 := replay [state3] ⟨block3,True.intro⟩ state4 (by decide +kernel)
  have block5 : Closed witness state5 := replay [state0,state2,state4] ⟨block0,block2,block4,True.intro⟩ state5 (by decide +kernel)
  have block6 : Closed witness state6 := replay [] True.intro state6 (by decide +kernel)
  have block7 : Closed witness state7 := replay [state6] ⟨block6,True.intro⟩ state7 (by decide +kernel)
  have block8 : Closed witness state8 := replay [] True.intro state8 (by decide +kernel)
  have block9 : Closed witness state9 := replay [state7,state8] ⟨block7,block8,True.intro⟩ state9 (by decide +kernel)
  have block10 : Closed witness state10 := replay [] True.intro state10 (by decide +kernel)
  have block11 : Closed witness state11 := replay [state10] ⟨block10,True.intro⟩ state11 (by decide +kernel)
  have block12 : Closed witness state12 := replay [] True.intro state12 (by decide +kernel)
  have block13 : Closed witness state13 := replay [state12] ⟨block12,True.intro⟩ state13 (by decide +kernel)
  have block14 : Closed witness state14 := replay [state13] ⟨block13,True.intro⟩ state14 (by decide +kernel)
  have block15 : Closed witness state15 := replay [state11,state14] ⟨block11,block14,True.intro⟩ state15 (by decide +kernel)
  have block16 : Closed witness state16 := replay [] True.intro state16 (by decide +kernel)
  have block17 : Closed witness state17 := replay [state16] ⟨block16,True.intro⟩ state17 (by decide +kernel)
  have block18 : Closed witness state18 := replay [] True.intro state18 (by decide +kernel)
  have block19 : Closed witness state19 := replay [state18] ⟨block18,True.intro⟩ state19 (by decide +kernel)
  have block20 : Closed witness state20 := replay [] True.intro state20 (by decide +kernel)
  have block21 : Closed witness state21 := replay [state19,state20] ⟨block19,block20,True.intro⟩ state21 (by decide +kernel)
  have block22 : Closed witness state22 := replay [] True.intro state22 (by decide +kernel)
  have block23 : Closed witness state23 := replay [] True.intro state23 (by decide +kernel)
  have block24 : Closed witness state24 := replay [state23] ⟨block23,True.intro⟩ state24 (by decide +kernel)
  have block25 : Closed witness state25 := replay [state24] ⟨block24,True.intro⟩ state25 (by decide +kernel)
  have block26 : Closed witness state26 := replay [] True.intro state26 (by decide +kernel)
  have block27 : Closed witness state27 := replay [state25,state26] ⟨block25,block26,True.intro⟩ state27 (by decide +kernel)
  have block28 : Closed witness state28 := replay [state27] ⟨block27,True.intro⟩ state28 (by decide +kernel)
  have block29 : Closed witness state29 := replay [] True.intro state29 (by decide +kernel)
  have block30 : Closed witness state30 := replay [state29] ⟨block29,True.intro⟩ state30 (by decide +kernel)
  have block31 : Closed witness state31 := replay [] True.intro state31 (by decide +kernel)
  have block32 : Closed witness state32 := replay [state28,state30,state31] ⟨block28,block30,block31,True.intro⟩ state32 (by decide +kernel)
  have block33 : Closed witness state33 := replay [] True.intro state33 (by decide +kernel)
  have block34 : Closed witness state34 := replay [state32,state33] ⟨block32,block33,True.intro⟩ state34 (by decide +kernel)
  have block35 : Closed witness state35 := replay [state21,state22,state34] ⟨block21,block22,block34,True.intro⟩ state35 (by decide +kernel)
  have block36 : Closed witness state36 := replay [] True.intro state36 (by decide +kernel)
  have block37 : Closed witness state37 := replay [state36] ⟨block36,True.intro⟩ state37 (by decide +kernel)
  have block38 : Closed witness state38 := replay [] True.intro state38 (by decide +kernel)
  have block39 : Closed witness state39 := replay [] True.intro state39 (by decide +kernel)
  have block40 : Closed witness state40 := replay [state38,state39] ⟨block38,block39,True.intro⟩ state40 (by decide +kernel)
  have block41 : Closed witness state41 := replay [] True.intro state41 (by decide +kernel)
  have block42 : Closed witness state42 := replay [state41] ⟨block41,True.intro⟩ state42 (by decide +kernel)
  have block43 : Closed witness state43 := replay [] True.intro state43 (by decide +kernel)
  have block44 : Closed witness state44 := replay [] True.intro state44 (by decide +kernel)
  have block45 : Closed witness state45 := replay [state44] ⟨block44,True.intro⟩ state45 (by decide +kernel)
  have block46 : Closed witness state46 := replay [state43,state45] ⟨block43,block45,True.intro⟩ state46 (by decide +kernel)
  have block47 : Closed witness state47 := replay [state40,state42,state46] ⟨block40,block42,block46,True.intro⟩ state47 (by decide +kernel)
  have block48 : Closed witness state48 := replay [state37,state47] ⟨block37,block47,True.intro⟩ state48 (by decide +kernel)
  have block49 : Closed witness state49 := replay [state48] ⟨block48,True.intro⟩ state49 (by decide +kernel)
  have block50 : Closed witness state50 := replay [] True.intro state50 (by decide +kernel)
  have block51 : Closed witness state51 := replay [] True.intro state51 (by decide +kernel)
  have block52 : Closed witness state52 := replay [state15,state17,state35,state49,state50,state51] ⟨block15,block17,block35,block49,block50,block51,True.intro⟩ state52 (by decide +kernel)
  have block53 : Closed witness state53 := replay [state5,state9,state52] ⟨block5,block9,block52,True.intro⟩ state53 (by decide +kernel)
  have block54 : Closed witness state54 := replay [] True.intro state54 (by decide +kernel)
  have block55 : Closed witness state55 := replay [] True.intro state55 (by decide +kernel)
  have block56 : Closed witness state56 := replay [state54,state55] ⟨block54,block55,True.intro⟩ state56 (by decide +kernel)
  have block57 : Closed witness state57 := replay [state56] ⟨block56,True.intro⟩ state57 (by decide +kernel)
  have block58 : Closed witness state58 := replay [] True.intro state58 (by decide +kernel)
  have block59 : Closed witness state59 := replay [state57,state58] ⟨block57,block58,True.intro⟩ state59 (by decide +kernel)
  have block60 : Closed witness state60 := replay [] True.intro state60 (by decide +kernel)
  have block61 : Closed witness state61 := replay [] True.intro state61 (by decide +kernel)
  have block62 : Closed witness state62 := replay [state61] ⟨block61,True.intro⟩ state62 (by decide +kernel)
  have block63 : Closed witness state63 := replay [] True.intro state63 (by decide +kernel)
  have block64 : Closed witness state64 := replay [state60,state62,state63] ⟨block60,block62,block63,True.intro⟩ state64 (by decide +kernel)
  have block65 : Closed witness state65 := replay [] True.intro state65 (by decide +kernel)
  have block66 : Closed witness state66 := replay [state64,state65] ⟨block64,block65,True.intro⟩ state66 (by decide +kernel)
  have block67 : Closed witness state67 := replay [] True.intro state67 (by decide +kernel)
  have block68 : Closed witness state68 := replay [state67] ⟨block67,True.intro⟩ state68 (by decide +kernel)
  have block69 : Closed witness state69 := replay [state68] ⟨block68,True.intro⟩ state69 (by decide +kernel)
  have block70 : Closed witness state70 := replay [] True.intro state70 (by decide +kernel)
  have block71 : Closed witness state71 := replay [] True.intro state71 (by decide +kernel)
  have block72 : Closed witness state72 := replay [] True.intro state72 (by decide +kernel)
  have block73 : Closed witness state73 := replay [] True.intro state73 (by decide +kernel)
  have block74 : Closed witness state74 := replay [state71,state72,state73] ⟨block71,block72,block73,True.intro⟩ state74 (by decide +kernel)
  have block75 : Closed witness state75 := replay [state74] ⟨block74,True.intro⟩ state75 (by decide +kernel)
  have block76 : Closed witness state76 := replay [] True.intro state76 (by decide +kernel)
  have block77 : Closed witness state77 := replay [] True.intro state77 (by decide +kernel)
  have block78 : Closed witness state78 := replay [state76,state77] ⟨block76,block77,True.intro⟩ state78 (by decide +kernel)
  have block79 : Closed witness state79 := replay [] True.intro state79 (by decide +kernel)
  have block80 : Closed witness state80 := replay [state70,state75,state78,state79] ⟨block70,block75,block78,block79,True.intro⟩ state80 (by decide +kernel)
  have block81 : Closed witness state81 := replay [] True.intro state81 (by decide +kernel)
  have block82 : Closed witness state82 := replay [] True.intro state82 (by decide +kernel)
  have block83 : Closed witness state83 := replay [] True.intro state83 (by decide +kernel)
  have block84 : Closed witness state84 := replay [] True.intro state84 (by decide +kernel)
  have block85 : Closed witness state85 := replay [state82,state83,state84] ⟨block82,block83,block84,True.intro⟩ state85 (by decide +kernel)
  have block86 : Closed witness state86 := replay [] True.intro state86 (by decide +kernel)
  have block87 : Closed witness state87 := replay [state80,state81,state85,state86] ⟨block80,block81,block85,block86,True.intro⟩ state87 (by decide +kernel)
  have block88 : Closed witness state88 := replay [] True.intro state88 (by decide +kernel)
  have block89 : Closed witness state89 := replay [] True.intro state89 (by decide +kernel)
  have block90 : Closed witness state90 := replay [state88,state89] ⟨block88,block89,True.intro⟩ state90 (by decide +kernel)
  have block91 : Closed witness state91 := replay [] True.intro state91 (by decide +kernel)
  have block92 : Closed witness state92 := replay [] True.intro state92 (by decide +kernel)
  have block93 : Closed witness state93 := replay [] True.intro state93 (by decide +kernel)
  have block94 : Closed witness state94 := replay [state92,state93] ⟨block92,block93,True.intro⟩ state94 (by decide +kernel)
  have block95 : Closed witness state95 := replay [] True.intro state95 (by decide +kernel)
  have block96 : Closed witness state96 := replay [] True.intro state96 (by decide +kernel)
  have block97 : Closed witness state97 := replay [] True.intro state97 (by decide +kernel)
  have block98 : Closed witness state98 := replay [] True.intro state98 (by decide +kernel)
  have block99 : Closed witness state99 := replay [state97,state98] ⟨block97,block98,True.intro⟩ state99 (by decide +kernel)
  have block100 : Closed witness state100 := replay [] True.intro state100 (by decide +kernel)
  have block101 : Closed witness state101 := replay [state100] ⟨block100,True.intro⟩ state101 (by decide +kernel)
  have block102 : Closed witness state102 := replay [state101] ⟨block101,True.intro⟩ state102 (by decide +kernel)
  have block103 : Closed witness state103 := replay [] True.intro state103 (by decide +kernel)
  have block104 : Closed witness state104 := replay [state102,state103] ⟨block102,block103,True.intro⟩ state104 (by decide +kernel)
  have block105 : Closed witness state105 := replay [state95,state96,state99,state104] ⟨block95,block96,block99,block104,True.intro⟩ state105 (by decide +kernel)
  have block106 : Closed witness state106 := replay [state87,state90,state91,state94,state105] ⟨block87,block90,block91,block94,block105,True.intro⟩ state106 (by decide +kernel)
  have block107 : Closed witness state107 := replay [] True.intro state107 (by decide +kernel)
  have block108 : Closed witness state108 := replay [] True.intro state108 (by decide +kernel)
  have block109 : Closed witness state109 := replay [state108] ⟨block108,True.intro⟩ state109 (by decide +kernel)
  have block110 : Closed witness state110 := replay [state107,state109] ⟨block107,block109,True.intro⟩ state110 (by decide +kernel)
  have block111 : Closed witness state111 := replay [] True.intro state111 (by decide +kernel)
  have block112 : Closed witness state112 := replay [state111] ⟨block111,True.intro⟩ state112 (by decide +kernel)
  have block113 : Closed witness state113 := replay [] True.intro state113 (by decide +kernel)
  have block114 : Closed witness state114 := replay [] True.intro state114 (by decide +kernel)
  have block115 : Closed witness state115 := replay [state113,state114] ⟨block113,block114,True.intro⟩ state115 (by decide +kernel)
  have block116 : Closed witness state116 := replay [] True.intro state116 (by decide +kernel)
  have block117 : Closed witness state117 := replay [] True.intro state117 (by decide +kernel)
  have block118 : Closed witness state118 := replay [state117] ⟨block117,True.intro⟩ state118 (by decide +kernel)
  have block119 : Closed witness state119 := replay [state118] ⟨block118,True.intro⟩ state119 (by decide +kernel)
  have block120 : Closed witness state120 := replay [state119] ⟨block119,True.intro⟩ state120 (by decide +kernel)
  have block121 : Closed witness state121 := replay [] True.intro state121 (by decide +kernel)
  have block122 : Closed witness state122 := replay [state121] ⟨block121,True.intro⟩ state122 (by decide +kernel)
  have block123 : Closed witness state123 := replay [state116,state120,state122] ⟨block116,block120,block122,True.intro⟩ state123 (by decide +kernel)
  have block124 : Closed witness state124 := replay [] True.intro state124 (by decide +kernel)
  have block125 : Closed witness state125 := replay [] True.intro state125 (by decide +kernel)
  have block126 : Closed witness state126 := replay [] True.intro state126 (by decide +kernel)
  have block127 : Closed witness state127 := replay [state124,state125,state126] ⟨block124,block125,block126,True.intro⟩ state127 (by decide +kernel)
  have block128 : Closed witness state128 := replay [] True.intro state128 (by decide +kernel)
  have block129 : Closed witness state129 := replay [state128] ⟨block128,True.intro⟩ state129 (by decide +kernel)
  have block130 : Closed witness state130 := replay [state129] ⟨block129,True.intro⟩ state130 (by decide +kernel)
  have block131 : Closed witness state131 := replay [] True.intro state131 (by decide +kernel)
  have block132 : Closed witness state132 := replay [state131] ⟨block131,True.intro⟩ state132 (by decide +kernel)
  have block133 : Closed witness state133 := replay [] True.intro state133 (by decide +kernel)
  have block134 : Closed witness state134 := replay [] True.intro state134 (by decide +kernel)
  have block135 : Closed witness state135 := replay [] True.intro state135 (by decide +kernel)
  have block136 : Closed witness state136 := replay [state134,state135] ⟨block134,block135,True.intro⟩ state136 (by decide +kernel)
  have block137 : Closed witness state137 := replay [] True.intro state137 (by decide +kernel)
  have block138 : Closed witness state138 := replay [] True.intro state138 (by decide +kernel)
  have block139 : Closed witness state139 := replay [] True.intro state139 (by decide +kernel)
  have block140 : Closed witness state140 := replay [state137,state138,state139] ⟨block137,block138,block139,True.intro⟩ state140 (by decide +kernel)
  have block141 : Closed witness state141 := replay [state133,state136,state140] ⟨block133,block136,block140,True.intro⟩ state141 (by decide +kernel)
  have block142 : Closed witness state142 := replay [] True.intro state142 (by decide +kernel)
  have block143 : Closed witness state143 := replay [state132,state141,state142] ⟨block132,block141,block142,True.intro⟩ state143 (by decide +kernel)
  have block144 : Closed witness state144 := replay [] True.intro state144 (by decide +kernel)
  have block145 : Closed witness state145 := replay [] True.intro state145 (by decide +kernel)
  have block146 : Closed witness state146 := replay [] True.intro state146 (by decide +kernel)
  have block147 : Closed witness state147 := replay [] True.intro state147 (by decide +kernel)
  have block148 : Closed witness state148 := replay [state145,state146,state147] ⟨block145,block146,block147,True.intro⟩ state148 (by decide +kernel)
  have block149 : Closed witness state149 := replay [] True.intro state149 (by decide +kernel)
  have block150 : Closed witness state150 := replay [] True.intro state150 (by decide +kernel)
  have block151 : Closed witness state151 := replay [] True.intro state151 (by decide +kernel)
  have block152 : Closed witness state152 := replay [state150,state151] ⟨block150,block151,True.intro⟩ state152 (by decide +kernel)
  have block153 : Closed witness state153 := replay [] True.intro state153 (by decide +kernel)
  have block154 : Closed witness state154 := replay [state153] ⟨block153,True.intro⟩ state154 (by decide +kernel)
  have block155 : Closed witness state155 := replay [state154] ⟨block154,True.intro⟩ state155 (by decide +kernel)
  have block156 : Closed witness state156 := replay [state144,state148,state149,state152,state155] ⟨block144,block148,block149,block152,block155,True.intro⟩ state156 (by decide +kernel)
  have block157 : Closed witness state157 := replay [] True.intro state157 (by decide +kernel)
  have block158 : Closed witness state158 := replay [state157] ⟨block157,True.intro⟩ state158 (by decide +kernel)
  have block159 : Closed witness state159 := replay [] True.intro state159 (by decide +kernel)
  have block160 : Closed witness state160 := replay [state158,state159] ⟨block158,block159,True.intro⟩ state160 (by decide +kernel)
  have block161 : Closed witness state161 := replay [] True.intro state161 (by decide +kernel)
  have block162 : Closed witness state162 := replay [state161] ⟨block161,True.intro⟩ state162 (by decide +kernel)
  have block163 : Closed witness state163 := replay [] True.intro state163 (by decide +kernel)
  have block164 : Closed witness state164 := replay [state156,state160,state162,state163] ⟨block156,block160,block162,block163,True.intro⟩ state164 (by decide +kernel)
  have block165 : Closed witness state165 := replay [] True.intro state165 (by decide +kernel)
  have block166 : Closed witness state166 := replay [] True.intro state166 (by decide +kernel)
  have block167 : Closed witness state167 := replay [] True.intro state167 (by decide +kernel)
  have block168 : Closed witness state168 := replay [state167] ⟨block167,True.intro⟩ state168 (by decide +kernel)
  have block169 : Closed witness state169 := replay [state168] ⟨block168,True.intro⟩ state169 (by decide +kernel)
  have block170 : Closed witness state170 := replay [state164,state165,state166,state169] ⟨block164,block165,block166,block169,True.intro⟩ state170 (by decide +kernel)
  have block171 : Closed witness state171 := replay [state130,state143,state170] ⟨block130,block143,block170,True.intro⟩ state171 (by decide +kernel)
  have block172 : Closed witness state172 := replay [state123,state127,state171] ⟨block123,block127,block171,True.intro⟩ state172 (by decide +kernel)
  have block173 : Closed witness state173 := replay [state59,state66,state69,state106,state110,state112,state115,state172] ⟨block59,block66,block69,block106,block110,block112,block115,block172,True.intro⟩ state173 (by decide +kernel)
  have block174 : Closed witness state174 := replay [state53,state173] ⟨block53,block173,True.intro⟩ state174 (by decide +kernel)
  have block175 : Closed witness state175 := replay [] True.intro state175 (by decide +kernel)
  have block176 : Closed witness state176 := replay [] True.intro state176 (by decide +kernel)
  have block177 : Closed witness state177 := replay [] True.intro state177 (by decide +kernel)
  have block178 : Closed witness state178 := replay [] True.intro state178 (by decide +kernel)
  have block179 : Closed witness state179 := replay [state177,state178] ⟨block177,block178,True.intro⟩ state179 (by decide +kernel)
  have block180 : Closed witness state180 := replay [] True.intro state180 (by decide +kernel)
  have block181 : Closed witness state181 := replay [] True.intro state181 (by decide +kernel)
  have block182 : Closed witness state182 := replay [] True.intro state182 (by decide +kernel)
  have block183 : Closed witness state183 := replay [] True.intro state183 (by decide +kernel)
  have block184 : Closed witness state184 := replay [state183] ⟨block183,True.intro⟩ state184 (by decide +kernel)
  have block185 : Closed witness state185 := replay [] True.intro state185 (by decide +kernel)
  have block186 : Closed witness state186 := replay [state176,state179,state180,state181,state182,state184,state185] ⟨block176,block179,block180,block181,block182,block184,block185,True.intro⟩ state186 (by decide +kernel)
  have block187 : Closed witness state187 := replay [] True.intro state187 (by decide +kernel)
  have block188 : Closed witness state188 := replay [state174,state175,state186,state187] ⟨block174,block175,block186,block187,True.intro⟩ state188 (by decide +kernel)
  exact block188
open Finset

theorem forced_127 (p : ℕ) (pp : p.Prime) (big : 2^200≤p) (pm : p%3=2)
    (R : Finset ℕ) (pr : ∀r∈R, Nat.Prime r ∧ 107≤r)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-20)*1062153*(∏r∈R,r)) : 127∈R := by
  classical
  obtain ⟨q,qr,qbig,inv,uniq,lo,hi⟩ := ResidualSieve.v20_seed_inventory pp big pm pr bal
  have fit : Fits ⟨106,[3,3,3,3,31,47],1,1⟩ (R.erase q) := by
    refine ⟨inv,uniq,by decide,?_,?_⟩
    · simpa [lower] using lo
    · have eq : upper=((2:ℚ)^20/1062153)*(1+1/(2:ℚ)^200)+1/(2:ℚ)^200 := by
        norm_num [upper,highNum,highDen]
      simpa [eq] using hi
  by_contra absent
  exact closed_impossible finiteRoot _ (fun h => absent (Finset.mem_erase.mp h).2) fit
end ReservedCase

#print axioms ReservedCase.forced_127
