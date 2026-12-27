/-
FH.PE_Ltr: two facts on the letters of A.5 that (c) of Lemma A.7 uses. `let_even`: every letter is even: a nonzero entry in the site basis changes the total parity by 0 ("the letters are even", for the signs). `let_conn`: a letter with a set that is not connected is zero ("A vertex set is connected within one slab": the brackets of disjoint sets are 0 in (A9)). No axioms, no `sorry`.
-/
import FH.PC_A6
import FH.PE_Cfg
import FH.PB_A7
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
open scoped Kronecker
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
/-! ## graded matrices -/
section gr
variable {I : Type} [Fintype I] [DecidableEq I] (p : I → ZMod 2)
def Gd2 (k : ZMod 2) (A : Matrix I I ℂ) : Prop := ∀ q r, A q r ≠ 0 → p q + p r = k
variable {p} {k l : ZMod 2} {A B : Matrix I I ℂ}
lemma Gd2.zero : Gd2 p k (0 : Matrix I I ℂ) := fun q r h => absurd rfl h
lemma Gd2.one : Gd2 p 0 (1 : Matrix I I ℂ) := fun q r h => by
  by_cases e : q = r
  · rw [e, CharTwo.add_self_eq_zero]
  · exact absurd (one_apply_ne e) h
lemma Gd2.star (h : Gd2 p k A) : Gd2 p k Aᴴ := fun q r n => by rw [add_comm]; exact h r q fun c => n (by rw [conjTranspose_apply, c, star_zero])
lemma Gd2.mul (h : Gd2 p k A) (h' : Gd2 p l B) : Gd2 p (k + l) (A * B) := fun q r n => by
  rw [mul_apply] at n; obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  rw [← h q s (left_ne_zero_of_mul hs), ← h' s r (right_ne_zero_of_mul hs)]
  calc _ = p q + p r + 0 := (add_zero _).symm
    _ = p q + p r + (p s + p s) := by rw [CharTwo.add_self_eq_zero]
    _ = _ := by ring
lemma Gd2.mul0 (h : Gd2 p 0 A) (h' : Gd2 p 0 B) : Gd2 p 0 (A * B) := by have := h.mul h'; rwa [add_zero] at this
lemma Gd2.add (h : Gd2 p k A) (h' : Gd2 p k B) : Gd2 p k (A + B) := fun q r n => by
  by_cases c : A q r = 0
  · exact h' q r fun e => n (by rw [Matrix.add_apply, c, e, add_zero])
  · exact h q r c
lemma Gd2.smul (z : ℂ) (h : Gd2 p k A) : Gd2 p k (z • A) := fun q r n => h q r fun c => n (by rw [Matrix.smul_apply, c, smul_zero])
lemma Gd2.neg (h : Gd2 p k A) : Gd2 p k (-A) := by have := h.smul (-1); rwa [neg_one_smul] at this
lemma Gd2.sub (h : Gd2 p k A) (h' : Gd2 p k B) : Gd2 p k (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
end gr
section S
variable {D : Local} {b : SBas D} {s : FHG.Shape} {X : Finset s.V}
def p1 (q : s.V → Loc) : ZMod 2 := ∑ y, (pL (q y) : ZMod 2)
def p2 (q : (s.V → Loc) × (s.V → Loc)) : ZMod 2 := p1 q.1 + p1 q.2
abbrev Ev (A : M2 s) : Prop := Gd2 p2 0 A
def kz (k : Bool) : ZMod 2 := if k then 1 else 0
lemma Al.gd {k : Bool} {A : M1 s} (h : Al (ord s) X k A) : Gd2 p1 (kz k) A := by
  induction h with
  | one => exact .one
  | @c x hx m =>
    intro q r n
    unfold cOp at n; rw [diagonal_mul, emb_ap] at n
    have n := right_ne_zero_of_mul n
    split_ifs at n with e
    · unfold p1; rw [← Finset.sum_add_distrib, Finset.sum_eq_single x]
      · rw [← Nat.cast_add]; exact (ZMod.natCast_eq_one_iff_odd).2 (Nat.odd_iff.2 (FH.PC.cl_par n))
      · intro y _ hy; rw [e y hy, CharTwo.add_self_eq_zero]
      · intro c; exact absurd (Finset.mem_univ _) c
    · exact absurd rfl n
  | star _ ih => exact ih.star
  | @mul k l A B _ _ a c =>
    have := a.mul c; have e : kz k + kz l = kz (xor k l) := by cases k <;> cases l <;> decide
    rwa [e] at this
  | add _ _ a c => exact a.add c
  | smul z _ a => exact a.smul z
lemma e1 {A : M1 s} (h : Al (ord s) X false A) : Ev (l1 A) := fun q r n => by
  unfold l1 at n; rw [kroneckerMap_apply, one_apply] at n
  split_ifs at n with e
  · have := (Al.gd h) q.1 r.1 (left_ne_zero_of_mul n)
    unfold p2; rw [e]; calc _ = (p1 q.1 + p1 r.1) + (p1 r.2 + p1 r.2) := by ring
      _ = _ := by rw [this, CharTwo.add_self_eq_zero]; rfl
  · exact absurd (mul_zero _) n
lemma e2 {A : M1 s} (h : Al (ord s) X false A) : Ev (l2 A) := fun q r n => by
  unfold l2 at n; rw [kroneckerMap_apply, one_apply] at n
  split_ifs at n with e
  · have := (Al.gd h) q.2 r.2 (right_ne_zero_of_mul n)
    unfold p2; rw [e]; calc _ = (p1 q.2 + p1 r.2) + (p1 r.1 + p1 r.1) := by ring
      _ = _ := by rw [this, CharTwo.add_self_eq_zero]; rfl
  · exact absurd (zero_mul _) n
lemma etw {A : M1 s} (h : Al (ord s) X false A) : Ev (tw2 s A) := by unfold FH.PA.tw2 two; exact (e1 h).add (e2 h)
lemma ePP (hD : D.Good) : Ev (PP D s X) := (e1 (X := X) (.PX hD)).mul0 (e2 (X := X) (.PX hD))
lemma eQQ (hD : D.Good) : Ev (QQ' D s X) := Gd2.one.sub (ePP hD)
lemma eCxy (hD : D.Good) {x y : s.V} (hx : x ∈ X) (hy : y ∈ X) : Ev (Cxy D x y) :=
  ((e1 (FH.PC.bF_Al hD hx)).star.mul0 (e2 (FH.PC.bF_Al hD hy))).add ((e2 (FH.PC.bF_Al hD hx)).star.mul0 (e1 (FH.PC.bF_Al hD hy)))
theorem mat_ev (hD : D.Good) (ε : ℝ) (hor : Bool) (l : Lt s) : Ev (l.mat D ε hor) := by
  rcases l with a | p | e | p | p | p | p | p
  · exact .smul _ (etw (FH.PC.Al.QXQ hD (FH.PB.Wh_Al s a)))
  · exact .smul _ (etw (FH.PC.Al.QXQ hD (FH.PB.A2h_Al hD s p.1 p.2).1))
  · refine .smul _ (etw (X := Xe s e) (FH.PC.Al.QXQ hD (.add (.smul _ .one) (.smul _ (.add (.emb (ev_diag _) ?_) (.emb (ev_diag _) ?_)))))) <;> simp [FH.PA.Xe]
  · have h0 : Al (ord s) (Xe s p.1) false ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) := .mul' (.star (FH.PC.bF_Al hD (by simp [FH.PA.Xe]))) (FH.PC.bF_Al hD (by simp [FH.PA.Xe]))
    have h : Al (ord s) (Xe s p.1) false (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by split_ifs; exacts [h0, h0.star]
    exact .smul _ (((e1 h).mul0 (Gd2.one.sub (e2 (X := Xe s p.1) (.PX hD)))).add ((e2 h).mul0 (Gd2.one.sub (e1 (X := Xe s p.1) (.PX hD)))))
  · show Ev (if p.1.1.2 = hor then _ else _)
    have c : Ev (FH.P.Cxy D (bsn p.1) (bfs p.1)) := eCxy (X := Xe s p.1) hD (by simp [FH.PA.Xe]) (by simp [FH.PA.Xe])
    split_ifs
    · exact ((eQQ hD).mul0 c).mul0 (eQQ hD)
    · exact ((eQQ hD).mul0 c.star.neg).mul0 (eQQ hD)
    · exact .zero
  · have h0 : Al (ord s) {p.1} false (D.bF p.1 : M1 s) := FH.PC.bF_Al hD (by simp)
    refine ((eQQ hD).mul0 (etw (X := {p.1}) ?_)).mul0 (eQQ hD)
    split_ifs; exacts [h0.star, h0]
  · have h : Al (ord s) (ser1 D s p.1 p.2.1 p.2.2).1 false (ser1 D s p.1 p.2.1 p.2.2).2 := .smul _ (FH.PC.nst_Al hD _ (.sub (FH.PB.Wh_Al s _) (.smul _ (.offX hD (FH.PB.Wh_Al s _)))) _ _)
    show Ev (if _ then _ else _); split_ifs
    · exact .smul _ (etw h)
    · exact .zero
  · have h : Al (ord s) (ser2 D s p.1 p.2).1 false (ser2 D s p.1 p.2).2 := .smul _ (FH.PC.nst_Al hD _ (.offX hD (FH.PB.A2h_Al hD s _ _).1) _ _)
    show Ev (if _ then _ else _); split_ifs
    · exact .zero
    · exact .smul _ (etw h)
/-- a nonzero entry in the site basis conserves the total parity -/
theorem sit_ev {A : M2 s} (h : Ev A) (β α : s.V → b.Λ) (n : sit b s A β α ≠ 0) : ∑ x, b.par (β x) = ∑ x, b.par (α x) := by
  have u : ∀ (γ : s.V → b.Λ) p, Um b s γ p ≠ 0 → ∑ x, b.par (γ x) = p2 p := fun γ p hp => by
    unfold Um at hp
    have hp := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (star_ne_zero.1 hp))
    unfold p2 p1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [FH.PC.par_nz b _ _ (hp x hx)]; push_cast; rfl
  unfold sit at n; rw [mul_apply] at n
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
  have h1 := left_ne_zero_of_mul hr; have h2 := right_ne_zero_of_mul hr
  rw [conjTranspose_apply] at h2; have h2 := star_ne_zero.1 h2
  rw [mul_apply] at h1; obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [u _ _ (left_ne_zero_of_mul hq), u _ _ h2]
  have := h q r (right_ne_zero_of_mul hq)
  have h2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  exact h2 _ _ this
end S
/-! ## connected sets -/
section con
variable {D : Local} {d : ℕ} [NeZero d]
lemma nbS_e (e : Bd (FHG.tor d)) : nbS d (bfs e) (bsn e) := by
  obtain ⟨⟨x, h⟩, q⟩ := e
  have hx1 : x.1.1 < d := x.1.2
  have hx2 : x.2.1 < d := x.2.2
  have key : ∀ k : ℕ, k < d → (if k + 1 < d then k + 1 else 0) = (((k : ℤ) + 1) % d).toNat := fun k hk => by
    split_ifs with c
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [show ((k : ℤ) + 1) = d by omega, Int.emod_self]; rfl
  have kk : ∀ k : ℕ, k < d → k = (((k : ℤ)) % d).toNat := fun k hk => by rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have dl : ∀ k : ℕ, (if k + 1 < d then k + 1 else 0) < d := fun k => by { have := NeZero.pos d; split_ifs with h; exacts [h, this] }
  have a := (Option.some_get q).symm
  show nbS d x (Option.get _ q)
  generalize Option.get _ q = z at a
  cases h
  · refine .inr (.inr (.inl ?_))
    show tp d (((x.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) + 1) = z
    have a : (if h : x.2.1 + 1 < d then some (x.1, ⟨x.2.1 + 1, h⟩) else if true = true then some (x.1, ⟨0, NeZero.pos d⟩) else none : Option (Fin d × Fin d)) = some z := a
    have : z = (x.1, ⟨if x.2.1 + 1 < d then x.2.1 + 1 else 0, dl _⟩) := by
      split_ifs at a with c <;> (rw [← Option.some.inj a]; simp [c])
    rw [this]; exact Prod.ext (Fin.ext (kk _ hx1).symm) (Fin.ext (key _ hx2).symm)
  · refine .inl ?_
    show tp d (((x.1 : ℕ) : ℤ) + 1, ((x.2 : ℕ) : ℤ)) = z
    have a : (if h : x.1.1 + 1 < d then some (⟨x.1.1 + 1, h⟩, x.2) else if true = true then some (⟨0, NeZero.pos d⟩, x.2) else none : Option (Fin d × Fin d)) = some z := a
    have : z = (⟨if x.1.1 + 1 < d then x.1.1 + 1 else 0, dl _⟩, x.2) := by
      split_ifs at a with c <;> (rw [← Option.some.inj a]; simp [c])
    rw [this]; exact Prod.ext (Fin.ext (key _ hx1).symm) (Fin.ext (kk _ hx2).symm)
lemma nbS_symm {x y : Sl d} (h : nbS d x y) : nbS d y x := by
  rcases h with h | h | h | h; exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]
abbrev Cn (X : Finset (FHG.tor d).V) : Prop := CnX (S := (FHG.tor d).V) (nbS d) X
lemma Cn.pair (e : Bd (FHG.tor d)) : Cn (d := d) {bfs e, bsn e} := by
  have h := nbS_e e
  have m1 : bfs e ∈ ({bfs e, bsn e} : Finset (FHG.tor d).V) := by simp
  have m2 : bsn e ∈ ({bfs e, bsn e} : Finset (FHG.tor d).V) := by simp
  refine ⟨⟨_, m1⟩, fun x hx y hy => ?_⟩
  have hx : x = bfs e ∨ x = bsn e := by simpa using hx
  have hy : y = bfs e ∨ y = bsn e := by simpa using hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact .refl
  · exact .single ⟨m1, m2, h⟩
  · exact .single ⟨m2, m1, nbS_symm h⟩
  · exact .refl
lemma Cn.un {X Y : Finset (FHG.tor d).V} (hX : Cn X) (hY : Cn Y) (n : ¬ Disjoint X Y) : Cn (X ∪ Y) := by
  obtain ⟨z, zX, zY⟩ := Finset.not_disjoint_iff.1 n
  have mX : ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ nbS d a b) x y := fun x hx y hy =>
    (hX.2 x hx y hy).mono fun a b h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩
  have mY : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ nbS d a b) x y := fun x hx y hy =>
    (hY.2 x hx y hy).mono fun a b h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩
  refine ⟨⟨z, Finset.mem_union_left _ zX⟩, fun x hx y hy => ?_⟩
  refine Relation.ReflTransGen.trans (b := z) ?_ ?_
  · rcases Finset.mem_union.1 hx with h | h; exacts [mX x h z zX, mY x h z zY]
  · rcases Finset.mem_union.1 hy with h | h; exacts [mX z zX y h, mY z zY y h]
/-- zero, or on a connected set -/
def ZC (A : As (FHG.tor d)) : Prop := A.2 = 0 ∨ Cn (d := d) A.1
lemma ZC.br {A B : As (FHG.tor d)} (hA : ZC A) (hB : ZC B) : ZC (FH.PA.br (FHG.tor d) A B) := by
  unfold ZC FH.PA.br; dsimp only
  by_cases c : Disjoint A.1 B.1
  · exact .inl (if_pos c)
  · rw [if_neg c]
    rcases hA with h | h
    · left; rw [h]; simp
    rcases hB with h' | h'
    · left; rw [h']; simp
    exact .inr (h.un h' c)
lemma ZC.foldl {α : Type} (f : α → As (FHG.tor d)) (hf : ∀ a, ZC (f a)) : ∀ (l : List α) (A : As (FHG.tor d)), ZC A → ZC (l.foldl (fun B a => FH.PA.br (FHG.tor d) (f a) B) A)
  | [], A, h => h
  | a :: l, A, h => ZC.foldl f hf l _ ((hf a).br h)
lemma XA_cn (a : At (FHG.tor d)) : Cn (d := d) (XA (FHG.tor d) a) := .pair a.1
lemma ZC.A2h (p : At (FHG.tor d) × At (FHG.tor d)) : ZC (FH.PA.A2h D (FHG.tor d) p.1 p.2) := ZC.br (.inr (XA_cn _)) (.inr (XA_cn _))
lemma ZC.S2h (p : At (FHG.tor d) × At (FHG.tor d)) : ZC (FH.PA.S2h D (FHG.tor d) p) := by
  rcases ZC.A2h (D := D) p with h | h
  · left; show D.SX _ _ _ = 0; rw [h]; exact (FH.HX.U.SXl D (ord (FHG.tor d)) _).map_zero
  · exact .inr h
lemma ZC.nst {A : As (FHG.tor d)} (h : ZC A) (l1 l2) : ZC (FH.PA.nst D (FHG.tor d) A l1 l2) :=
  ZC.foldl (fun p => FH.PA.S2h D (FHG.tor d) p) (fun p => ZC.S2h p) l2 _ (ZC.foldl (fun a => (XA (FHG.tor d) a, SA D (FHG.tor d) a)) (fun a => .inr (XA_cn a)) l1 A h)
lemma tw_zero : tw2 (FHG.tor d) (0 : M1 (FHG.tor d)) = 0 := by unfold FH.PA.tw2 two l1 l2; simp
/-- **a letter that does not vanish has a connected set** -/
theorem let_conn (ε : ℝ) (hor : Bool) (l : Lt (FHG.tor d)) : l.mat D ε hor = 0 ∨ Cn (d := d) (l.X D) := by
  rcases l with a | p | e | p | p | p | p | p
  · exact .inr (XA_cn a)
  · rcases ZC.A2h (D := D) p with h | h
    · left; show _ • tw2 _ (_ * (FH.PA.A2h D (FHG.tor d) p.1 p.2).2 * _) = 0; rw [h, Matrix.mul_zero, Matrix.zero_mul, tw_zero, smul_zero]
    · exact .inr h
  · exact .inr (.pair e)
  · exact .inr (.pair p.1)
  · exact .inr (.pair p.1)
  · right
    refine ⟨⟨p.1, Finset.mem_singleton_self _⟩, fun x hx y hy => ?_⟩
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  · have h : ZC (FH.PA.nst D (FHG.tor d) (XA (FHG.tor d) p.1, Wh D (FHG.tor d) p.1 - ((p.2.1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA (FHG.tor d) p.1) (Wh D (FHG.tor d) p.1)) p.2.1 p.2.2) := .nst (.inr (XA_cn _)) _ _
    rcases h with h | h
    · left
      have : (ser1 D (FHG.tor d) p.1 p.2.1 p.2.2).2 = 0 := by unfold ser1; dsimp only; rw [h, smul_zero]
      show (if _ then _ • tw2 _ (ser1 D (FHG.tor d) p.1 p.2.1 p.2.2).2 else 0) = 0
      rw [this, tw_zero, smul_zero, ite_self]
    · exact .inr h
  · have h0 : ZC (d := d) ((FH.PA.A2h D (FHG.tor d) p.1.1 p.1.2).1, D.offX (FH.PA.A2h D (FHG.tor d) p.1.1 p.1.2).1 (FH.PA.A2h D (FHG.tor d) p.1.1 p.1.2).2) := by
      rcases ZC.A2h (D := D) p.1 with h | h
      · left; show D.offX _ _ = 0; rw [h]; unfold Local.offX; simp
      · exact .inr h
    rcases h0.nst (D := D) [] p.2 with h | h
    · left
      have : (ser2 D (FHG.tor d) p.1 p.2).2 = 0 := by unfold ser2; dsimp only; rw [h, smul_zero]
      show (if _ then 0 else _ • tw2 _ (ser2 D (FHG.tor d) p.1 p.2).2) = 0
      rw [this, tw_zero, smul_zero, ite_self]
    · exact .inr h
/-- **the letters are even**, as in the weight `swF` -/
theorem let_even (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) (n : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0) :
    ∑ x, (Ysy b ε hor d).par (β x) = ∑ x, (Ysy b ε hor d).par (α x) := by
  have pp : ∀ i, (Ysy b ε hor d).par i = b.par i := fun i => by
    show (if b.succ i then 0 else b.par i) = _
    split_ifs with c
    · unfold SBas.succ at c; obtain ⟨a, rfl⟩ := of_decide_eq_true c; exact (FH.PC.par_lab b hD a).symm
    · rfl
  simp only [pp]; exact sit_ev (mat_ev hD ε hor l) β α n
end con
end FH.PE
#print axioms FH.PE.let_conn
#print axioms FH.PE.let_even
