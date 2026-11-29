import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1

/-! Finite donor certificate. The modulus contains all available simple odd components and a sufficient power of two. Testing divisibility first leaves only eight values for which a primality test is relevant. -/

namespace DonorCertificate
private def M : ℕ := 346252976305519898682654720
local instance fastPrime (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p
private def check (z : ℕ) : Bool :=
  M%(z+1) != 0 || !(decide z.Prime) || !(decide (2*z-1).Prime)
set_option maxRecDepth 6000 in
private theorem block0 : ∀ i : Fin 128, check (41251+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block1 : ∀ i : Fin 128, check (42019+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block2 : ∀ i : Fin 128, check (42787+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block3 : ∀ i : Fin 128, check (43555+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block4 : ∀ i : Fin 128, check (44323+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block5 : ∀ i : Fin 128, check (45091+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block6 : ∀ i : Fin 128, check (45859+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block7 : ∀ i : Fin 128, check (46627+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block8 : ∀ i : Fin 128, check (47395+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block9 : ∀ i : Fin 128, check (48163+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block10 : ∀ i : Fin 128, check (48931+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block11 : ∀ i : Fin 128, check (49699+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block12 : ∀ i : Fin 128, check (50467+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block13 : ∀ i : Fin 128, check (51235+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block14 : ∀ i : Fin 128, check (52003+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block15 : ∀ i : Fin 128, check (52771+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block16 : ∀ i : Fin 128, check (53539+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block17 : ∀ i : Fin 128, check (54307+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block18 : ∀ i : Fin 128, check (55075+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block19 : ∀ i : Fin 128, check (55843+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block20 : ∀ i : Fin 128, check (56611+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block21 : ∀ i : Fin 128, check (57379+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block22 : ∀ i : Fin 128, check (58147+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block23 : ∀ i : Fin 128, check (58915+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block24 : ∀ i : Fin 128, check (59683+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block25 : ∀ i : Fin 128, check (60451+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block26 : ∀ i : Fin 128, check (61219+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block27 : ∀ i : Fin 128, check (61987+6*i.val) = true := by decide +kernel
set_option maxRecDepth 6000 in
private theorem block28 : ∀ i : Fin 128, check (62755+6*i.val) = true := by decide +kernel

private theorem numeric {z : ℕ} (hz : z.Prime) (lo : 41249≤z) (hi : z≤63472)
    (mod : z%3=1) (hq : (2*z-1).Prime) : ¬ z+1 ∣ M := by
  have odd := hz.eq_two_or_odd
  let i : Fin 128 := ⟨((z-41251)/6)%128, Nat.mod_lt _ (by decide)⟩
  have bound : (z-41251)/768 ≤ 28 := by omega
  have lower : 41251≤z := by omega
  have val : z=41251+768*((z-41251)/768)+6*i.val := by dsimp [i]; omega
  have ok : check z = true := by
    rw [val]
    interval_cases (z-41251)/768
    · exact block0 i
    · exact block1 i
    · exact block2 i
    · exact block3 i
    · exact block4 i
    · exact block5 i
    · exact block6 i
    · exact block7 i
    · exact block8 i
    · exact block9 i
    · exact block10 i
    · exact block11 i
    · exact block12 i
    · exact block13 i
    · exact block14 i
    · exact block15 i
    · exact block16 i
    · exact block17 i
    · exact block18 i
    · exact block19 i
    · exact block20 i
    · exact block21 i
    · exact block22 i
    · exact block23 i
    · exact block24 i
    · exact block25 i
    · exact block26 i
    · exact block27 i
    · exact block28 i

  intro dvd
  have rem := Nat.mod_eq_zero_of_dvd dvd
  simp [check,rem,hz,hq] at ok


end DonorCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1.H1 := by
  exact fun _ hp lo hi res hq => DonorCertificate.numeric hp lo hi res hq
