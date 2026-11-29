import OMAStatements.S_oeis_a119486

namespace FiveGame
open OMA.S_oeis_a119486

abbrev Token := ℕ × ℕ

def weight (ts : List Token) := (ts.map Prod.snd).sum

inductive Models (d : ℕ) (s : Finset ℕ) : List Token → List ℕ → Prop
| nil : Models d s [] []
| cons {x w : ℕ} {chunk rest : List ℕ} {ts : List Token}
    (size : chunk.length ≡ w [MOD d])
    (content : chunk = [x] ∨ ∀ y ∈ chunk, y ∉ s)
    (tail : Models d s ts rest) : Models d s ((x,w)::ts) (chunk ++ rest)

theorem Models.len {d s ts l} (h : Models d s ts l) : l.length ≡ weight ts [MOD d] := by
  induction h with
  | nil => rfl
  | cons sz _ _ ih => simpa [weight] using sz.add ih

theorem Models.join {d s u v a b} (h : Models d s u a) (g : Models d s v b) :
    Models d s (u++v) (a++b) := by
  induction h with
  | nil => simpa using g
  | cons sz ct _ ih => simpa only [List.cons_append,List.append_assoc] using Models.cons sz ct ih

theorem Models.hit {d s ts l} (h : Models d s ts l) (j : ℕ) (hj : j < l.length)
    (hx : l[j] ∈ s) : ∃ u v w, ts = u ++ (l[j],w)::v ∧
      Models d s u (l.take j) ∧ Models d s v (l.drop (j+1)) := by
  induction h generalizing j with
  | nil => simp at hj
  | @cons x w chunk rest ts sz ct ht ih =>
    by_cases hb : j < chunk.length
    · rw [List.getElem_append_left hb] at hx ⊢
      rcases ct with eq | hnone
      · subst chunk
        have z : j = 0 := by simpa using hb
        subst j
        exact ⟨[],ts,w,rfl,Models.nil,by simpa using ht⟩
      · exact (hnone _ (List.getElem_mem hb) hx).elim
    · have hle : chunk.length ≤ j := Nat.le_of_not_gt hb
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hle
      have hi : i < rest.length := by simpa using hj
      have he : (chunk ++ rest)[chunk.length + i] = rest[i] := by
        rw [List.getElem_append_right (by omega)]; simp
      rw [he] at hx ⊢
      obtain ⟨u,v,a,hu,hpre,hpost⟩ := ih i hi hx
      refine ⟨(x,w)::u,v,a,by simp [hu],?_,?_⟩
      · rw [List.take_length_add_append]; exact Models.cons sz ct hpre
      · simpa only [Nat.add_assoc,List.drop_length_add_append] using hpost

def check (d c : ℕ) (s : Finset ℕ) : ℕ → List Token → Bool
| 0, _ => true
| t+1, ts => (List.range ts.length).any fun j =>
    (ts.getD j (0,0)).1 ∈ s &&
    c % Nat.gcd d (weight ts) == (weight (ts.take j)+1) % Nat.gcd d (weight ts) &&
    check d c s t (ts.drop (j+1) ++ ts.take j)


theorem check_step {d c s t u v x w} (hx : x ∈ s)
    (hc : c ≡ weight u + 1 [MOD Nat.gcd d (weight (u ++ (x,w)::v))])
    (hr : check d c s t (v++u) = true) :
    check d c s (t+1) (u ++ (x,w)::v) = true := by
  apply List.any_eq_true.mpr
  refine ⟨u.length,List.mem_range.mpr (by simp),?_⟩
  have hg : (u ++ (x,w)::v).getD u.length (0,0) = (x,w) := by
    simp [List.getD_eq_getElem?_getD]
  have ht : (u ++ (x,w)::v).take u.length = u := by simp
  have hd : (u ++ (x,w)::v).drop (u.length+1) = v := by simp
  simpa [hg,ht,hd,hx,hc,hr]

theorem sound {d c s k} (hk : 0 < k) (hkc : c ≡ k [MOD d]) :
    ∀ t fuel ts l, Models d s ts l → t ≤ fuel → t ≤ l.length →
    (∀ x ∈ (elimOrder k fuel l).take t, x ∈ s) → check d c s t ts = true := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro fuel ts l hm hf hl hall
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hne : l ≠ [] := by intro h; simp [h] at hl
      let j := (k-1) % l.length
      have hj : j < l.length := Nat.mod_lt _ (by omega)
      have hg : l.getD j 0 = l[j] := by simp [List.getD_eq_getElem?_getD,hj]
      have he : elimOrder k (fuel+1) l = l[j] ::
          elimOrder k fuel (l.drop (j+1) ++ l.take j) := by simp [elimOrder,hne,j] at hg ⊢; exact hg
      rw [he,List.take_succ_cons] at hall
      have hx := hall l[j] (by simp)
      obtain ⟨u,v,w,hu,ha,hb⟩ := hm.hit j hj hx
      let g := Nat.gcd d (weight ts)
      have hgd : g ∣ d := Nat.gcd_dvd_left _ _
      have hgl : g ∣ l.length := (hm.len.dvd_iff hgd).mpr (Nat.gcd_dvd_right _ _)
      have h1 : j+1 ≡ k [MOD g] := by
        have z := ((Nat.mod_modEq (k-1) l.length).of_dvd hgl).add_right 1
        simpa [j,Nat.sub_add_cancel hk] using z
      have h2 : j+1 ≡ weight u+1 [MOD g] := by
        have z := (ha.len.of_dvd hgd).add_right 1
        simpa [List.length_take,Nat.min_eq_left hj.le] using z
      have hc := ((hkc.of_dvd hgd).trans h1.symm).trans h2
      rw [hu]
      apply check_step hx
      · simpa only [g,hu] using hc
      · apply ih fuel _ _ (hb.join ha) (by omega)
        · simp only [List.length_append,List.length_drop,List.length_take]; omega
        · intro x h; exact hall x (by simp [h])


def addGap (w : ℕ) : List Token → List Token
  | (0,v)::ts => (0,w+v)::ts
  | ts => (0,w)::ts

theorem gap {d s ts l chunk w} (hn : 0 ∉ s) (sz : chunk.length ≡ w [MOD d])
    (ho : ∀ x ∈ chunk, x ∉ s) (h : Models d s ts l) :
    Models d s (addGap w ts) (chunk++l) := by
  cases h with
  | nil => simpa [addGap] using Models.cons (x:=0) sz (Or.inr ho) (Models.nil (d:=d) (s:=s))
  | @cons x v first rest ts sz' ct ht =>
    cases x with
    | zero =>
      have ho' : ∀ x ∈ first, x ∉ s := by
        rcases ct with h | h
        · subst first; simpa using hn
        · exact h
      have hall : ∀ x ∈ chunk++first, x ∉ s := by
        intro x hx; exact (List.mem_append.mp hx).elim (ho x) (ho' x)
      simpa [addGap,List.append_assoc] using
        Models.cons (x:=0) (by simpa using sz.add sz' : (chunk++first).length ≡ w+v [MOD d])
          (Or.inr hall) ht
    | succ x =>
      exact Models.cons sz (Or.inr ho) (Models.cons sz' ct ht)

def encode (s : Finset ℕ) : List ℕ → List Token
  | [] => []
  | x::xs => if x ∈ s then (x,1)::encode s xs else addGap 1 (encode s xs)

theorem encode_models {s : Finset ℕ} (hn : 0 ∉ s) (d : ℕ) (l : List ℕ) :
    Models d s (encode s l) l := by
  induction l with
  | nil => exact Models.nil
  | cons x xs ih =>
    by_cases h : x ∈ s
    · simpa [encode,h] using Models.cons (chunk:=[x]) (w:=1) (by rfl) (Or.inl rfl) ih
    · simpa [encode,h] using gap (chunk:=[x]) (w:=1) hn (by rfl) (by simpa using h) ih

def template (s : Finset ℕ) (b : ℕ) := encode s (List.range' 1 b) ++ [(0,0)]

theorem no_generated {s : Finset ℕ} {d b n : ℕ} (hd : 0 < d) (hb : b ≤ n)
    (hc : n-b ≡ 0 [MOD d]) (hs : s ⊆ Finset.Icc 1 b)
    (ht : s.card ≤ n)
    (cert : ∀ c : Fin d, check d c.val s s.card (template s b) = false) : ¬ Generated n s := by
  rintro ⟨k,hk,he⟩
  have hn : 0 ∉ s := fun h => by simpa using hs h
  let tail := List.range' (1+b) (n-b)
  have disj : ∀ x ∈ tail, x ∉ s := by
    intro x hx h
    have hz := (Finset.mem_Icc.mp (hs h)).2
    have hz' := (List.mem_range'_1.mp hx).1
    omega
  have tailModel : Models d s [(0,0)] tail := by
    simpa using Models.cons (x:=0) (chunk:=tail) (w:=0)
      (by simpa [tail] using hc) (Or.inr disj) (Models.nil (d:=d) (s:=s))
  have hh := (encode_models hn d (List.range' 1 b)).join tailModel
  have eq : List.range' 1 b ++ tail = List.range' 1 n := by
    apply (List.range'_eq_append_iff).mpr ⟨b,hb,rfl,by simp [tail]⟩ |>.symm
  rw [eq] at hh
  have hh' := sound hk (Nat.mod_modEq k d) s.card n _ _ hh ht (by simpa using ht)
    (fun x hx => he ▸ List.mem_toFinset.mpr hx)
  have hc' := cert ⟨k%d,Nat.mod_lt _ hd⟩
  exact Bool.noConfusion (hh'.symm.trans hc')


private def s20 : Finset ℕ := {1,2,3,4,6,20}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert20 : ∀ c : Fin 60, check 60 c.val s20 s20.card (template s20 20) = false := by
  decide +kernel

private theorem row20 (n : ℕ) (hn : 20 ≤ n) (hr : (n-20) % 60 = 0) : InA119486 n := by
  have hs : s20 ⊆ Finset.Icc 1 20 := by decide +kernel
  have hc : s20.card = 6 := by decide +kernel
  exact ⟨by omega,s20,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert20⟩

private def s25 : Finset ℕ := {1,2,3,6,11,16}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert25 : ∀ c : Fin 60, check 60 c.val s25 s25.card (template s25 25) = false := by
  decide +kernel

private theorem row25 (n : ℕ) (hn : 25 ≤ n) (hr : (n-25) % 60 = 0) : InA119486 n := by
  have hs : s25 ⊆ Finset.Icc 1 25 := by decide +kernel
  have hc : s25.card = 6 := by decide +kernel
  exact ⟨by omega,s25,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert25⟩

private def s35 : Finset ℕ := {1,10,11,16,20,22}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert35 : ∀ c : Fin 60, check 60 c.val s35 s35.card (template s35 35) = false := by
  decide +kernel

private theorem row35 (n : ℕ) (hn : 35 ≤ n) (hr : (n-35) % 60 = 0) : InA119486 n := by
  have hs : s35 ⊆ Finset.Icc 1 35 := by decide +kernel
  have hc : s35.card = 6 := by decide +kernel
  exact ⟨by omega,s35,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert35⟩

private def s40 : Finset ℕ := {1,2,3,8,14,19}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert40 : ∀ c : Fin 60, check 60 c.val s40 s40.card (template s40 40) = false := by
  decide +kernel

private theorem row40 (n : ℕ) (hn : 40 ≤ n) (hr : (n-40) % 60 = 0) : InA119486 n := by
  have hs : s40 ⊆ Finset.Icc 1 40 := by decide +kernel
  have hc : s40.card = 6 := by decide +kernel
  exact ⟨by omega,s40,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert40⟩

private def s50 : Finset ℕ := {1,3,6,11,13,16}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert50 : ∀ c : Fin 60, check 60 c.val s50 s50.card (template s50 50) = false := by
  decide +kernel

private theorem row50 (n : ℕ) (hn : 50 ≤ n) (hr : (n-50) % 60 = 0) : InA119486 n := by
  have hs : s50 ⊆ Finset.Icc 1 50 := by decide +kernel
  have hc : s50.card = 6 := by decide +kernel
  exact ⟨by omega,s50,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert50⟩

private def s55 : Finset ℕ := {1,5,28,30,31,33}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert55 : ∀ c : Fin 60, check 60 c.val s55 s55.card (template s55 55) = false := by
  decide +kernel

private theorem row55 (n : ℕ) (hn : 55 ≤ n) (hr : (n-55) % 60 = 0) : InA119486 n := by
  have hs : s55 ⊆ Finset.Icc 1 55 := by decide +kernel
  have hc : s55.card = 6 := by decide +kernel
  exact ⟨by omega,s55,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert55⟩

private def s65 : Finset ℕ := {1,2,3,8,9,19}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert65 : ∀ c : Fin 60, check 60 c.val s65 s65.card (template s65 65) = false := by
  decide +kernel

private theorem row65 (n : ℕ) (hn : 65 ≤ n) (hr : (n-65) % 60 = 0) : InA119486 n := by
  have hs : s65 ⊆ Finset.Icc 1 65 := by decide +kernel
  have hc : s65.card = 6 := by decide +kernel
  exact ⟨by omega,s65,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert65⟩

private def s70 : Finset ℕ := {5,7,13,16,21,22}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cert70 : ∀ c : Fin 60, check 60 c.val s70 s70.card (template s70 70) = false := by
  decide +kernel

private theorem row70 (n : ℕ) (hn : 70 ≤ n) (hr : (n-70) % 60 = 0) : InA119486 n := by
  have hs : s70 ⊆ Finset.Icc 1 70 := by decide +kernel
  have hc : s70.card = 6 := by decide +kernel
  exact ⟨by omega,s70,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=60) (by decide) hn hr hs (by omega) cert70⟩

/-- Every multiple of five above ten that is coprime to three has a forbidden subset. -/
theorem multiples_five (n : ℕ) (hn : 10 < n) (h5 : 5 ∣ n) (h3 : ¬ 3 ∣ n) : InA119486 n := by
  have hmod5 := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 60)
  have hmod3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 60)
  have hh := Nat.mod_lt n (by decide : 0 < 60)
  have cases : n % 60 = 20 ∨ n % 60 = 25 ∨ n % 60 = 35 ∨ n % 60 = 40 ∨ n % 60 = 50 ∨ n % 60 = 55 ∨ n % 60 = 5 ∨ n % 60 = 10 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · exact row20 n (by omega) (by omega)
  · exact row25 n (by omega) (by omega)
  · exact row35 n (by omega) (by omega)
  · exact row40 n (by omega) (by omega)
  · exact row50 n (by omega) (by omega)
  · exact row55 n (by omega) (by omega)
  · exact row65 n (by omega) (by omega)
  · exact row70 n (by omega) (by omega)

end FiveGame

#print axioms FiveGame.multiples_five
