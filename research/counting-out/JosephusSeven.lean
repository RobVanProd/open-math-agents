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


def branches (m r : ℕ) (next : List Token → Bool) (pre : List Token) (off : ℕ) :
    List Token → Bool
| [] => false
| (x,w)::ts =>
    (x != 0 && (off+1) % m == r && next (ts ++ pre)) ||
      branches m r next (pre ++ [(x,w)]) (off+w) ts

def search (c : ℕ) : List ℕ → List Token → Bool
| [], _ => true
| g::gs, ts => branches g (c%g) (search c gs) [] 0 ts

def mods (d n : ℕ) : ℕ → List ℕ
| 0 => []
| t+1 => Nat.gcd n d :: mods d (n-1) t

theorem mods_eq {d n b t : ℕ} (h : n ≡ b [MOD d]) (ht : t ≤ n) (hb : t ≤ b) :
    mods d n t = mods d b t := by
  induction t generalizing n b with
  | zero => rfl
  | succ t ih =>
    simp only [mods, h.gcd_eq, List.cons.injEq, true_and]
    exact ih (Nat.ModEq.sub_right (by omega) (by omega) h) (by omega) (by omega)

theorem branches_hit {m r : ℕ} {next : List Token → Bool} {u v : List Token}
    {x w : ℕ} (hx : x ≠ 0) (pre : List Token) (off : ℕ)
    (hr : (off + weight u + 1) % m = r) (hn : next (v ++ (pre ++ u)) = true) :
    branches m r next pre off (u ++ (x,w)::v) = true := by
  induction u generalizing pre off with
  | nil =>
    have he : (off+1)%m=r := by simpa [weight] using hr
    have hp : next (v++pre) = true := by simpa using hn
    simp [branches,hx,he,hp]
  | cons e u ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.cons_append,branches,Bool.or_eq_true]
    right
    apply ih
    · simpa [weight,Nat.add_assoc] using hr
    · simpa [List.append_assoc] using hn
theorem sound {d c s k} (hn : 0 ∉ s) (hk : 0 < k) (hkc : c ≡ k [MOD d]) :
    ∀ t fuel ts l, Models d s ts l → t ≤ fuel → t ≤ l.length →
    (∀ x ∈ (elimOrder k fuel l).take t, x ∈ s) → search c (mods d l.length t) ts = true := by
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
      let g := Nat.gcd l.length d
      have hgd : g ∣ d := Nat.gcd_dvd_right _ _
      have hgl : g ∣ l.length := Nat.gcd_dvd_left _ _
      have h1 : j+1 ≡ k [MOD g] := by
        have z := ((Nat.mod_modEq (k-1) l.length).of_dvd hgl).add_right 1
        simpa [j,Nat.sub_add_cancel hk] using z
      have h2 : j+1 ≡ weight u+1 [MOD g] := by
        have z := (ha.len.of_dvd hgd).add_right 1
        simpa [List.length_take,Nat.min_eq_left hj.le] using z
      have hc := ((hkc.of_dvd hgd).trans h1.symm).trans h2
      have hlen : (l.drop (j+1) ++ l.take j).length = l.length-1 := by
        simp only [List.length_append,List.length_drop,List.length_take]; omega
      have hrec := ih fuel _ _ (hb.join ha) (by omega) (by rw [hlen]; omega)
        (fun x h => hall x (by simp [h]))
      rw [hlen] at hrec
      rw [hu]
      simp only [mods,search]
      apply branches_hit (fun h => hn (h ▸ hx))
      · simpa [g,Nat.ModEq] using hc.symm
      · simpa using hrec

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
    (ht : s.card ≤ b)
    (cert : ∀ c : Fin d, search c.val (mods d b s.card) (template s b) = false) : ¬ Generated n s := by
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
  have hh' := sound hn hk (Nat.mod_modEq k d) s.card n _ _ hh (ht.trans hb) (by simpa using ht.trans hb)
    (fun x hx => he ▸ List.mem_toFinset.mpr hx)
  have hc' := cert ⟨k%d,Nat.mod_lt _ hd⟩
  have heq : n ≡ b [MOD d] := by
    have eq := hc.add_right b
    simpa [Nat.sub_add_cancel hb] using eq
  simp only [List.length_range'] at hh'
  rw [mods_eq heq (ht.trans hb) ht] at hh'
  exact Bool.noConfusion (hh'.symm.trans hc')


private def targets49 : Finset ℕ := {12,13,17,18,19,20,24,31}
private def tokens49 : List Token := [(0,11),(12,1),(13,1),(0,3),(17,1),(18,1),(19,1),(20,1),(0,3),(24,1),(0,6),(31,1),(0,18),(0,0)]
private def divisors49 : List ℕ := [7, 12, 1, 2, 3, 4, 1, 42]
set_option maxRecDepth 8000 in
private theorem list49 : template targets49 49 = tokens49 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert49 : ∀ c : Fin 84, search c.val divisors49 tokens49 = false := by decide +kernel

theorem seven_row49 (n : ℕ) (hn : 49 ≤ n) (hr : (n-49) % 84 = 0) : InA119486 n := by
  have hs : targets49 ⊆ Finset.Icc 1 49 := by decide +kernel
  have hc : targets49.card = 8 := by decide +kernel
  have hm : mods 84 49 8 = divisors49 := by decide +kernel
  exact ⟨by omega,targets49,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list49]; exact cert49)⟩

private def targets70 : Finset ℕ := {7,9,21,22,33,34,46,47}
private def tokens70 : List Token := [(0,6),(7,1),(0,1),(9,1),(0,11),(21,1),(22,1),(0,10),(33,1),(34,1),(0,11),(46,1),(47,1),(0,23),(0,0)]
private def divisors70 : List ℕ := [14, 3, 4, 1, 6, 1, 4, 21]
set_option maxRecDepth 8000 in
private theorem list70 : template targets70 70 = tokens70 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert70 : ∀ c : Fin 84, search c.val divisors70 tokens70 = false := by decide +kernel

theorem seven_row70 (n : ℕ) (hn : 70 ≤ n) (hr : (n-70) % 84 = 0) : InA119486 n := by
  have hs : targets70 ⊆ Finset.Icc 1 70 := by decide +kernel
  have hc : targets70.card = 8 := by decide +kernel
  have hm : mods 84 70 8 = divisors70 := by decide +kernel
  exact ⟨by omega,targets70,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list70]; exact cert70)⟩

private def targets28 : Finset ℕ := {12,13,14,15,16,17,18,20}
private def tokens28 : List Token := [(0,11),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(0,1),(20,1),(0,8),(0,0)]
private def divisors28 : List ℕ := [28, 3, 2, 1, 12, 1, 2, 21]
set_option maxRecDepth 8000 in
private theorem list28 : template targets28 28 = tokens28 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert28 : ∀ c : Fin 84, search c.val divisors28 tokens28 = false := by decide +kernel

theorem seven_row28 (n : ℕ) (hn : 28 ≤ n) (hr : (n-28) % 84 = 0) : InA119486 n := by
  have hs : targets28 ⊆ Finset.Icc 1 28 := by decide +kernel
  have hc : targets28.card = 8 := by decide +kernel
  have hm : mods 84 28 8 = divisors28 := by decide +kernel
  exact ⟨by omega,targets28,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list28]; exact cert28)⟩

private def targets91 : Finset ℕ := {5,16,27,38,54,65,76,87}
private def tokens91 : List Token := [(0,4),(5,1),(0,10),(16,1),(0,10),(27,1),(0,10),(38,1),(0,15),(54,1),(0,10),(65,1),(0,10),(76,1),(0,10),(87,1),(0,4),(0,0)]
private def divisors91 : List ℕ := [7, 6, 1, 4, 3, 2, 1, 84]
set_option maxRecDepth 8000 in
private theorem list91 : template targets91 91 = tokens91 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert91 : ∀ c : Fin 84, search c.val divisors91 tokens91 = false := by decide +kernel

theorem seven_row91 (n : ℕ) (hn : 91 ≤ n) (hr : (n-91) % 84 = 0) : InA119486 n := by
  have hs : targets91 ⊆ Finset.Icc 1 91 := by decide +kernel
  have hc : targets91.card = 8 := by decide +kernel
  have hm : mods 84 91 8 = divisors91 := by decide +kernel
  exact ⟨by omega,targets91,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list91]; exact cert91)⟩

private def targets98 : Finset ℕ := {7,8,21,36,49,64,77,92}
private def tokens98 : List Token := [(0,6),(7,1),(8,1),(0,12),(21,1),(0,14),(36,1),(0,12),(49,1),(0,14),(64,1),(0,12),(77,1),(0,14),(92,1),(0,6),(0,0)]
private def divisors98 : List ℕ := [14, 1, 12, 1, 2, 3, 4, 7]
set_option maxRecDepth 8000 in
private theorem list98 : template targets98 98 = tokens98 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert98 : ∀ c : Fin 84, search c.val divisors98 tokens98 = false := by decide +kernel

theorem seven_row98 (n : ℕ) (hn : 98 ≤ n) (hr : (n-98) % 84 = 0) : InA119486 n := by
  have hs : targets98 ⊆ Finset.Icc 1 98 := by decide +kernel
  have hc : targets98.card = 8 := by decide +kernel
  have hm : mods 84 98 8 = divisors98 := by decide +kernel
  exact ⟨by omega,targets98,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list98]; exact cert98)⟩

private def targets56 : Finset ℕ := {7,8,21,22,35,36,49,50}
private def tokens56 : List Token := [(0,6),(7,1),(8,1),(0,12),(21,1),(22,1),(0,12),(35,1),(36,1),(0,12),(49,1),(50,1),(0,6),(0,0)]
private def divisors56 : List ℕ := [28, 1, 6, 1, 4, 3, 2, 7]
set_option maxRecDepth 8000 in
private theorem list56 : template targets56 56 = tokens56 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert56 : ∀ c : Fin 84, search c.val divisors56 tokens56 = false := by decide +kernel

theorem seven_row56 (n : ℕ) (hn : 56 ≤ n) (hr : (n-56) % 84 = 0) : InA119486 n := by
  have hs : targets56 ⊆ Finset.Icc 1 56 := by decide +kernel
  have hc : targets56.card = 8 := by decide +kernel
  have hm : mods 84 56 8 = divisors56 := by decide +kernel
  exact ⟨by omega,targets56,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list56]; exact cert56)⟩

private def targets77 : Finset ℕ := {1,3,17,31,33,47,61,63}
private def tokens77 : List Token := [(1,1),(0,1),(3,1),(0,13),(17,1),(0,13),(31,1),(0,1),(33,1),(0,13),(47,1),(0,13),(61,1),(0,1),(63,1),(0,14),(0,0)]
private def divisors77 : List ℕ := [7, 4, 3, 2, 1, 12, 1, 14]
set_option maxRecDepth 8000 in
private theorem list77 : template targets77 77 = tokens77 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert77 : ∀ c : Fin 84, search c.val divisors77 tokens77 = false := by decide +kernel

theorem seven_row77 (n : ℕ) (hn : 77 ≤ n) (hr : (n-77) % 84 = 0) : InA119486 n := by
  have hs : targets77 ⊆ Finset.Icc 1 77 := by decide +kernel
  have hc : targets77.card = 8 := by decide +kernel
  have hm : mods 84 77 8 = divisors77 := by decide +kernel
  exact ⟨by omega,targets77,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list77]; exact cert77)⟩

private def targets203 : Finset ℕ := {5,7,64,66,80,108,110,124}
private def tokens203 : List Token := [(0,4),(5,1),(0,1),(7,1),(0,56),(64,1),(0,1),(66,1),(0,13),(80,1),(0,27),(108,1),(0,1),(110,1),(0,13),(124,1),(0,79),(0,0)]
private def divisors203 : List ℕ := [7, 2, 3, 4, 1, 6, 1, 28]
set_option maxRecDepth 8000 in
private theorem list203 : template targets203 203 = tokens203 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert203 : ∀ c : Fin 84, search c.val divisors203 tokens203 = false := by decide +kernel

theorem seven_row203 (n : ℕ) (hn : 203 ≤ n) (hr : (n-203) % 84 = 0) : InA119486 n := by
  have hs : targets203 ⊆ Finset.Icc 1 203 := by decide +kernel
  have hc : targets203.card = 8 := by decide +kernel
  have hm : mods 84 203 8 = divisors203 := by decide +kernel
  exact ⟨by omega,targets203,fun _ hx => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1,
    (Finset.mem_Icc.mp (hs hx)).2.trans hn⟩,
    no_generated (d:=84) (by decide) hn hr hs (by omega) (by rw [hc,hm,list203]; exact cert203)⟩
/-- Except for 35 and 119, every multiple of seven above 14 coprime to three has an eight-child obstruction. -/
theorem multiples_seven (n : ℕ) (hn : 14 < n) (h7 : 7 ∣ n) (h3 : ¬ 3 ∣ n)
    (e35 : n ≠ 35) (e119 : n ≠ 119) : InA119486 n := by
  have hmod7 := Nat.mod_mod_of_dvd n (by decide : 7 ∣ 84)
  have hmod3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 84)
  have hh := Nat.mod_lt n (by decide : 0 < 84)
  have cases : n % 84 = 49 ∨ n % 84 = 70 ∨ n % 84 = 28 ∨ n % 84 = 7 ∨ n % 84 = 14 ∨ n % 84 = 56 ∨ n % 84 = 77 ∨ n % 84 = 35 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · exact seven_row49 n (by omega) (by omega)
  · exact seven_row70 n (by omega) (by omega)
  · exact seven_row28 n (by omega) (by omega)
  · exact seven_row91 n (by omega) (by omega)
  · exact seven_row98 n (by omega) (by omega)
  · exact seven_row56 n (by omega) (by omega)
  · exact seven_row77 n (by omega) (by omega)
  · exact seven_row203 n (by omega) (by omega)

end FiveGame

#print axioms FiveGame.multiples_seven
