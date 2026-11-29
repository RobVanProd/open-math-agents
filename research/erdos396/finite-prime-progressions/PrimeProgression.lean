namespace Erdos396FinitePrime

open scoped BigOperators

/-- Refine any positive-modulus progression to pay an arbitrary surplus at one
prime. The carry block is compatible even when the old modulus contains p.
This is the CRT part of LeviathOfNoesia's construction in desk note 256582. -/
theorem one_prime_refinement (p k b r M : ℕ) (hp : p.Prime) (hM : 0 < M) :
    ∃ A d : ℕ, k < A ∧ r ≤ A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
      ∀ n : ℕ, A ≤ n → Nat.ModEq d n A →
        (n.descFactorial (k + 1)).factorization p + b ≤
          n.centralBinom.factorization p := by
  classical
  let u := r + M * (k + 1)
  have hku : k < u := by
    dsimp [u]
    nlinarith
  have hur : Nat.ModEq M u r := by
    simp [u, Nat.ModEq]
  let L := max M u
  have hLpow : L < p ^ L := Nat.lt_pow_self hp.one_lt
  have hMpow : M < p ^ L := (le_max_left M u).trans_lt hLpow
  have hupow : u < p ^ L := (le_max_right M u).trans_lt hLpow
  let D := ∑ i ∈ Finset.range (k + 1), (u - i).factorization p
  let H := D + b
  let E := L + H
  have hLE : L ≤ E := by dsimp [E]; omega
  have hpLE : p ^ L ≤ p ^ E := Nat.pow_le_pow_right hp.pos hLE
  let g := Nat.gcd M (p ^ E)
  have hgM : g ∣ M := Nat.gcd_dvd_left _ _
  have hgpE : g ∣ p ^ E := Nat.gcd_dvd_right _ _
  obtain ⟨t, _, hgt⟩ := (Nat.dvd_prime_pow hp).mp hgpE
  have hgtL : p ^ t < p ^ L := by
    rw [← hgt]
    exact (Nat.le_of_dvd hM hgM).trans_lt hMpow
  have htL : t ≤ L :=
    Nat.le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hgtL)
  have hgpL : g ∣ p ^ L := by
    rw [hgt]
    exact pow_dvd_pow p htL
  let R := u + p ^ E - p ^ L
  have hRsum : R + p ^ L = u + p ^ E := by
    dsimp [R]
    exact Nat.sub_add_cancel (hpLE.trans (Nat.le_add_left _ _))
  have hRug : Nat.ModEq g R u := by
    have hcancel : Nat.ModEq g (p ^ L) (p ^ E) :=
      hgpL.modEq_zero_nat.trans hgpE.zero_modEq_nat
    have hsum : Nat.ModEq g (R + p ^ L) (u + p ^ E) :=
      congrArg (fun x : ℕ => x % g) hRsum
    exact hcancel.add_right_cancel hsum
  have hcompatible : Nat.ModEq (Nat.gcd M (p ^ E)) r R :=
    (hur.of_dvd hgM).symm.trans hRug.symm
  obtain ⟨n₀, hn₀M, hn₀p⟩ :=
    Nat.chineseRemainder' (n := M) (m := p ^ E) (a := r) (b := R) hcompatible
  let d := M * p ^ E
  have hd : 0 < d := Nat.mul_pos hM (pow_pos hp.pos _)
  have hMd : M ∣ d := ⟨p ^ E, rfl⟩
  have hpd : p ^ E ∣ d := ⟨M, by dsimp [d]; ring⟩
  let A := n₀ + d * (k + r + 1)
  have hmul : k + r + 1 ≤ d * (k + r + 1) := by
    calc
      k + r + 1 = 1 * (k + r + 1) := by omega
      _ ≤ d * (k + r + 1) := Nat.mul_le_mul_right _ (by omega)
  have hkA : k < A := by dsimp [A]; omega
  have hrA : r ≤ A := by dsimp [A]; omega
  have hA₀ : Nat.ModEq d A n₀ := by
    simp [A, Nat.ModEq]
  have hAM : Nat.ModEq M A r := (hA₀.of_dvd hMd).trans hn₀M
  have hAp : Nat.ModEq (p ^ E) A R := (hA₀.of_dvd hpd).trans hn₀p
  have hRblock : Nat.ModEq (p ^ E) (R + p ^ L) u := by
    simp only [Nat.ModEq, hRsum, Nat.add_mod, Nat.mod_self, Nat.add_zero,
      Nat.mod_mod]
  refine ⟨A, d, hkA, hrA, hd, hMd, hAM, ?_⟩
  intro n hn hmod
  have hnp : Nat.ModEq (p ^ E) n R := (hmod.of_dvd hpd).trans hAp
  have hblock : Nat.ModEq (p ^ E) (n + p ^ L) u :=
    (hnp.add_right (p ^ L)).trans hRblock
  apply local_descFactorial_surplus hp (hkA.trans_le hn) hku hupow
  simpa only [E, H, D] using hblock

end Erdos396FinitePrime
