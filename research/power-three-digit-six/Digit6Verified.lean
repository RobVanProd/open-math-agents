import OMAReductions.R_oeis_a131616_R1
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Digit6
def table : Nat := 670347525083010374867097682475708136919364386489596337689291023886694379243637054327153057698793697565012760310628938192097417473333580854248196414090565337447837560825485383131101955529941931715076761179529627380380608284595550913904441826049137855217787255032482724939785203473608280099450316193856
def has (x : Nat) : Nat → Bool
 | 0 => false
 | n+1 => (table.testBit (x%1000)) || has (x/1000) n
def m : Nat := 10^204
def scan : Nat → Nat → Bool
 | 0, _ => true
 | n+1, x => has x 68 && scan n (3*x%m)

private theorem nonSix (j : Nat) : ∀ x : Nat, 6 ∉ Nat.digits 10 x → x / 10^j % 10 ≠ 6 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      simpa using fun (e : x % 10 = 6) => h.1 e.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · rw [Nat.digits_def' (by decide) hx, List.mem_cons, not_or] at h
      have t := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at t

private theorem table_sound : ∀ r : Fin 1000, table.testBit r.val = true →
    r.val % 10 = 6 ∨ r.val / 10 % 10 = 6 ∨ r.val / 100 % 10 = 6 := by
  decide +kernel

private theorem covered {x : Nat} (fuel : Nat) (h : has x fuel = true) :
    ∃ j < 3*fuel, x / 10^j % 10 = 6 := by
  induction fuel generalizing x with
  | zero => simp [has] at h
  | succ n ih =>
    simp only [has, Bool.or_eq_true] at h
    rcases h with ht | hr
    · have t := table_sound ⟨x%1000, Nat.mod_lt _ (by decide)⟩ ht
      dsimp only at t
      rcases t with a | b | c
      · exact ⟨0, by omega, by simp; omega⟩
      · exact ⟨1, by omega, by simp; omega⟩
      · exact ⟨2, by omega, by norm_num; omega⟩
    · obtain ⟨j,hj,hd⟩ := ih hr
      refine ⟨3+j, by omega, ?_⟩
      rwa [pow_add, ← Nat.div_div_eq_div_mul] 

private theorem unmod {x j : Nat} (hj : j < 204) :
    x % m / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨b,hb⟩ : ∃ b, 204 = j+(b+1) := ⟨204-j-1, by omega⟩
  unfold m
  rw [hb,pow_add,Nat.mod_mul_right_div_self,pow_succ,Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

theorem scan_sound (n k i : Nat) (hi : i < n) (h : scan n (3^k%m) = true) :
    6 ∈ Nat.digits 10 (3^(k+i)) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at h
    rcases i with _ | i
    · obtain ⟨j,hj,hd⟩ := covered 68 h.1
      have hi' : j < 204 := by omega
      rw [unmod hi'] at hd
      simpa only [Nat.add_zero] using (by
        by_contra hn
        exact nonSix j _ hn hd : 6 ∈ Nat.digits 10 (3^k))
    · have hv : 3 * (3^k % m) % m = 3^(k+1) % m := by
        rw [Nat.mul_mod_mod, pow_succ']; 
      have hs := h.2
      rw [hv] at hs
      simpa only [Nat.add_right_comm k 1 i, Nat.add_assoc] using ih (k+1) i (by omega) hs
def powR (k : Nat) : Nat :=
  if h : k = 0 then 1 else
    let b := powR (k/2)
    ((b*b % m) * (if k%2=0 then 1 else 3)) % m
termination_by k
decreasing_by omega

theorem powR_correct (k : Nat) : powR k = 3^k % m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [powR]
    split
    · next h => subst k; decide
    · next hn =>
      simp only [ih (k/2) (by omega)]
      have hp : 3^k = ((3^(k/2))*(3^(k/2))) * (if k%2=0 then 1 else 3) := by
        by_cases h : k%2=0
        · simp only [h, if_true, mul_one, ← pow_add]; congr 1; omega
        · simp only [h, if_false, ← pow_add, ← pow_succ]; congr 1; omega
      conv_rhs => rw [hp]
      simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem checkedInterval (k : Nat) (h₁ : 40000 ≤ k) (h₂ : k < 60000) :
    6 ∈ Nat.digits 10 (3^k) := by
  have h : scan 20000 (powR 40000) = true := by decide +kernel
  rw [powR_correct] at h
  have hs := scan_sound 20000 40000 (k-40000) (by omega) h
  simpa only [show 40000+(k-40000)=k by omega] using hs

private theorem checkedAt (k : Nat) (h : scan 1 (powR k) = true) :
    6 ∈ Nat.digits 10 (3^k) := by
  rw [powR_correct] at h
  simpa only [Nat.add_zero] using scan_sound 1 k 0 (by decide) h

theorem deepest : 6 ∈ Nat.digits 10 (3^841699031) :=
  checkedAt 841699031 (by decide +kernel)
private theorem firstAt (k d : Nat) (hd : d < 204) (hit : powR k / 10^d % 10 = 6)
    (miss : ∀ i : Fin d, powR k / 10^i.val % 10 ≠ 6) :
    3^k / 10^d % 10 = 6 ∧ ∀ i < d, 3^k / 10^i % 10 ≠ 6 := by
  rw [powR_correct, unmod hd] at hit
  refine ⟨hit, ?_⟩
  intro i hi
  have hx := miss ⟨i, hi⟩
  dsimp only at hx
  rwa [powR_correct, unmod (lt_trans hi hd)] at hx

theorem firstSixAt201 :
    3^841699031 / 10^201 % 10 = 6 ∧
      ∀ i < 201, 3^841699031 / 10^i % 10 ≠ 6 :=
  firstAt 841699031 201 (by decide) (by decide +kernel) (by decide +kernel)
end Digit6
#print axioms Digit6.checkedInterval
#print axioms Digit6.deepest
#print axioms Digit6.firstSixAt201

