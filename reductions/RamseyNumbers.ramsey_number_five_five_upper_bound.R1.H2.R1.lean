import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1

/-! The four numerical ceilings are those of Angeltveit and McKay, Section 3,
arXiv:2409.15709. Vertex deletions give successively smaller search spaces. -/
namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 21)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 → G.edgeFinset.card ≤ 107

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    115 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 117 →
    (∀ v, G.edgeFinset.card - 107 ≤ G.degree v) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    123 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 124 →
    (∀ v, G.edgeFinset.card - 114 ≤ G.degree v) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 → G.edgeFinset.card = 133 →
    (∀ v, 11 ≤ G.degree v ∧ G.degree v ≤ 13) →
    (univ.filter fun v => 11 < G.degree v).card ≤ 2 → False

theorem deletion_bound {n b : ℕ}
    (prev : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.CliqueFree 4 → Hᶜ.CliqueFree 5 → H.edgeFinset.card ≤ b)
    (G : SimpleGraph (Fin (n+1))) [DecidableRel G.Adj]
    (hc : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5) :
    (∀ v, G.edgeFinset.card - b ≤ G.degree v) ∧
      (n+1) * (G.edgeFinset.card - b) ≤ 2 * G.edgeFinset.card := by
  classical
  have low (v : Fin (n+1)) : G.edgeFinset.card - b ≤ G.degree v := by
    let S : Set (Fin (n+1)) := {v}ᶜ
    let H := G.induce S
    let f : H ↪g G := SimpleGraph.Embedding.induce S
    have hc' := hc.comap f.isContained
    have hi' := hi.comap (SimpleGraph.Embedding.complEquiv f).isContained
    have hn : Fintype.card S = n := by
      calc
        Fintype.card S = Fintype.card (Fin (n+1)) - Fintype.card ({v} : Set (Fin (n+1))) :=
          Fintype.card_compl_set ({v} : Set (Fin (n+1)))
        _ = n := by simp
    have he := OMA.Ramsey55.edge_bound_from_fin prev H hn hc' hi'
    change (G.induce {v}ᶜ).edgeFinset.card ≤ b at he
    rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet] at he
    omega
  refine ⟨low, ?_⟩
  calc
    (n+1) * (G.edgeFinset.card - b) = ∑ _v : Fin (n+1), (G.edgeFinset.card - b) := by simp
    _ ≤ ∑ v, G.degree v := sum_le_sum fun v _ => low v
    _ = _ := G.sum_degrees_eq_twice_card_edges

theorem upper22 (prev : H1) (core : H2) (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (hc : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5) : G.edgeFinset.card ≤ 114 := by
  obtain ⟨h,hs⟩ := deletion_bound (n:=21) prev G hc hi
  by_contra! bad
  exact core G hc hi bad (by omega) h

theorem upper23 (prev : H1) (c22 : H2) (c23 : H3)
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (hc : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5) : G.edgeFinset.card ≤ 122 := by
  obtain ⟨h,hs⟩ := deletion_bound (n:=22) (upper22 prev c22) G hc hi
  by_contra! bad
  exact c23 G hc hi bad (by omega) h

theorem upper24 (prev : H1) (c22 : H2) (c23 : H3) (c24 : H4)
    (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj]
    (hc : G.CliqueFree 4) (hi : Gᶜ.CliqueFree 5) : G.edgeFinset.card ≤ 132 := by
  classical
  obtain ⟨h,hs⟩ := deletion_bound (n:=23) (upper23 prev c22 c23) G hc hi
  by_contra! bad
  have he : G.edgeFinset.card = 133 := by omega
  have low (v : Fin 24) : 11 ≤ G.degree v := by simpa [he] using h v
  have eq : (∑ v, (G.degree v - 11)) + 24*11 = ∑ v, G.degree v := by
    have hh : ∀ v, G.degree v - 11 + 11 = G.degree v := fun v => Nat.sub_add_cancel (low v)
    simpa [sum_add_distrib] using sum_congr (s₁:=univ) rfl (fun v _ => hh v)
  have excess : ∑ v, (G.degree v - 11) = 2 := by
    rw [G.sum_degrees_eq_twice_card_edges,he] at eq
    omega
  apply c24 G hc hi he
  · intro v
    have hv : G.degree v - 11 ≤ ∑ w, (G.degree w - 11) :=
      single_le_sum (f:=fun w => G.degree w - 11) (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact ⟨low v,by omega⟩
  · calc
      (univ.filter fun v => 11 < G.degree v).card =
          ∑ v, (if 11 < G.degree v then 1 else 0 : ℕ) := by simp
      _ ≤ ∑ v, (G.degree v - 11) := sum_le_sum fun v _ => by split <;> omega
      _ = 2 := excess

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1.H2 := by
  intro h1 h2 h3 h4 n lo hi
  interval_cases n
  · simpa [H1] using h1
  · simpa using upper22 h1 h2
  · simpa using upper23 h1 h2 h3
  · simpa using upper24 h1 h2 h3 h4

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1
