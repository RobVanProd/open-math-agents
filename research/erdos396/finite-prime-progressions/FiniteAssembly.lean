namespace Erdos396FinitePrime

open scoped BigOperators

/-- A fixed finite collection of prime demands can be paid on a subprogression
of any prescribed positive-modulus progression. The stronger congruence form
makes successive refinements preserve all earlier demands. -/
theorem finite_prime_progression_aux (S : Finset ℕ) :
    ∀ k b r M : ℕ, 0 < M → (∀ p ∈ S, p.Prime) →
      ∃ A d : ℕ, k < A ∧ r ≤ A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
        ∀ n : ℕ, A ≤ n → Nat.ModEq d n A →
          ∀ p ∈ S, (n.descFactorial (k + 1)).factorization p + b ≤
            n.centralBinom.factorization p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro k b r M hM _
      let A := r + M * (k + 1)
      have hlarge : k < A := by dsimp [A]; nlinarith
      refine ⟨A, M, hlarge, ?_, hM, dvd_rfl, ?_, ?_⟩
      · dsimp [A]
        omega
      · simp [A, Nat.ModEq]
      · intro n hn hmod p hp
        simp at hp
  | @insert p S hp ih =>
      intro k b r M hM hprime
      have hpprime : p.Prime := hprime p (Finset.mem_insert_self _ _)
      have hS : ∀ q ∈ S, q.Prime :=
        fun q hq => hprime q (Finset.mem_insert_of_mem hq)
      obtain ⟨A, d, hkA, hrA, hd, hMd, hAr, hold⟩ := ih k b r M hM hS
      obtain ⟨B, e, hkB, hAB, he, hde, hBA, hnew⟩ :=
        one_prime_refinement p k b A d hpprime hd
      refine ⟨B, e, hkB, hrA.trans hAB, he, hMd.trans hde,
        (hBA.of_dvd hMd).trans hAr, ?_⟩
      intro n hn hmod q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hnew n hn hmod
      · exact hold n (hAB.trans hn) ((hmod.of_dvd hde).trans hBA) q hq

/-- Every prescribed progression contains a positive subprogression paying
an arbitrary fixed surplus at every prime in a fixed finite set. -/
theorem finite_prime_progression (k r M b : ℕ) (S : Finset ℕ)
    (hM : 0 < M) (hS : ∀ p ∈ S, p.Prime) :
    ∃ A d : ℕ, k < A ∧ 0 < d ∧ M ∣ d ∧ Nat.ModEq M A r ∧
      ∀ t p : ℕ, p ∈ S →
        ((A + d * t).descFactorial (k + 1)).factorization p + b ≤
          (A + d * t).centralBinom.factorization p := by
  obtain ⟨A, d, hk, _, hd, hMd, hAr, hpay⟩ :=
    finite_prime_progression_aux S k b r M hM hS
  refine ⟨A, d, hk, hd, hMd, hAr, ?_⟩
  intro t p hp
  apply hpay (A + d * t) (by omega) ?_ p hp
  simp [Nat.ModEq]

end Erdos396FinitePrime
