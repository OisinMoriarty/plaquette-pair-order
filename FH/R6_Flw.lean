/-
FH.R6_Flw: **the flow witness of Lemma A.5(7)** for the letters of `D`: a nonzero entry of a letter of degree `d` changes the doubled up counts by the divergence of an integer flow on the bonds inside the assigned set, of total size at most `d` (`flow_le`), and the assigned set has at most `d + 1` sites (`xcard_le`; with a disjoint pair the letter is zero). No axioms, no `sorry`.
-/
import FH.R6_Let
import FH.PC_Gam
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA FH.HX.Pm
open scoped Kronecker
set_option linter.all false
noncomputable section
namespace FH.R6
section site
variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}
/-- `A` conserves the up count of every site -/
def SC (A : Matrix (S → Loc) (S → Loc) ℂ) : Prop := ∀ s s', A s s' ≠ 0 → ∀ x, nup (s x) = nup (s' x)
lemma SC.cd {A : Matrix (S → Loc) (S → Loc) ℂ} (h : SC A) (f : (S → ℕ) → ℂ) : CD (fun s : S → Loc => f fun x => nup (s x)) A :=
  CD.of_entry fun i j hij => congrArg f (funext (h i j hij))
lemma SC.of_cd {A : Matrix (S → Loc) (S → Loc) ℂ} (h : ∀ f : (S → ℕ) → ℂ, CD (fun s : S → Loc => f fun x => nup (s x)) A) : SC A := fun s s' hs => by
  classical
  have := (h fun p => if p = fun x => nup (s x) then 1 else 0).entry hs
  simp only [if_true] at this
  by_contra hc
  rw [if_neg (fun e => hc fun x => (congrFun e x).symm)] at this; exact one_ne_zero this
variable {A B : Matrix (S → Loc) (S → Loc) ℂ}
lemma SC.mul (a : SC A) (b : SC B) : SC (A * B) := .of_cd fun f => (a.cd f).mul (b.cd f)
lemma SC.add (a : SC A) (b : SC B) : SC (A + B) := .of_cd fun f => (a.cd f).add (b.cd f)
lemma SC.sub (a : SC A) (b : SC B) : SC (A - B) := .of_cd fun f => (a.cd f).sub (b.cd f)
lemma SC.neg (a : SC A) : SC (-A) := .of_cd fun f => (a.cd f).neg
lemma SC.smul (c : ℂ) (a : SC A) : SC (c • A) := .of_cd fun f => (a.cd f).smul c
lemma SC.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix (S → Loc) (S → Loc) ℂ} (h : ∀ i, SC (A i)) : SC (∑ i ∈ s, A i) := .of_cd fun f => CD.sum s fun i _ => (h i).cd f
lemma SC.one : SC (1 : Matrix (S → Loc) (S → Loc) ℂ) := .of_cd fun f => CD.one
lemma SC.fcal (a : SC A) (g : ℝ → ℂ) : SC (fcal A g) := .of_cd fun f => (a.cd f).fcal g
lemma SC.star (a : SC A) : SC Aᴴ := fun s s' h x => (a s' s (fun h0 => h (by rw [conjTranspose_apply, h0, star_zero])) x).symm
lemma cOp_site {o : S → ℕ} {x : S} {m : LMode} {t s : S → Loc} (h : cOp o x m t s ≠ 0) (y : S) : nup (s y) = nup (t y) + if y = x ∧ m.2 = true then 1 else 0 := by
  rw [cOp_entry] at h
  have h1 : s x m = true ∧ t = FH.HR.rem s x m := by by_contra hc; exact h (if_neg hc)
  rw [h1.2]; unfold FH.HR.rem
  by_cases hy : y = x
  · subst hy; rw [Function.update_self]; refine (nup_upd (s y) m.1 m.2 h1.1).trans ?_; congr 1; by_cases h : m.2 = true <;> simp [h]
  · rw [Function.update_of_ne hy, if_neg fun h => hy h.1, add_zero]
/-- a hop from `y` to `x` -/
lemma hop_site {o : S → ℕ} {x y : S} {i j : ZMod 4} {σ : Bool} {s s' : S → Loc} (h : ((cOp o x (i,σ))ᴴ * cOp o y (j,σ)) s s' ≠ 0) (z : S) :
    (nup (s z) : ℤ) - nup (s' z) = (if z = x ∧ σ = true then 1 else 0) - if z = y ∧ σ = true then 1 else 0 := by
  rw [mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := cOp_site (fun e => left_ne_zero_of_mul ht (by rw [conjTranspose_apply, e, star_zero])) z
  have h2 := cOp_site (right_ne_zero_of_mul ht) z
  rw [h1, h2]; push_cast; ring
lemma hop_sc (o : S → ℕ) (x : S) (i j : ZMod 4) (σ : Bool) : SC ((cOp o x (i,σ))ᴴ * cOp o x (j,σ)) := fun s s' h z => by
  have := hop_site h z; rw [sub_self] at this; omega
lemma prodEmb_sc (O : S → Matrix Loc Loc ℂ) (h : ∀ x a b, O x a b ≠ 0 → nup a = nup b) : SC (prodEmb O) := fun s s' hs x =>
  h x _ _ ((Finset.prod_ne_zero_iff.mp hs) x (Finset.mem_univ x))
lemma hRaw_sc (o : S → ℕ) (x : S) : SC (hRaw o x) := by
  unfold hRaw
  refine SC.add (SC.neg (SC.sum _ fun j => SC.sum _ fun σ => SC.add (hop_sc o x _ _ _) (SC.star (hop_sc o x _ _ _)))) ?_
  exact SC.smul _ (SC.sum _ fun j => SC.mul (hop_sc o x _ _ _) (hop_sc o x _ _ _))
lemma hx_sc (o : S → ℕ) (x : S) : SC (D.hx o x) := by
  unfold Local.hx
  refine ((hRaw_sc o x).sub (SC.one.smul _)).sub (SC.smul _ (prodEmb_sc _ fun y a b h => ?_))
  split_ifs at h with hy
  · have : a = b := by by_contra hc; exact h (diagonal_apply_ne _ hc)
    rw [this]
  · exact (one_num a b h).1
lemma RX_sc (o : S → ℕ) (X : Finset S) : SC (D.RX o X) := SC.fcal (SC.sum _ fun x => hx_sc o x) _
variable (hD : D.Good)
include hD
lemma PX_sc (X : Finset S) : SC (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  refine prodEmb_sc _ fun x a b h => ?_
  split_ifs at h with hx
  · exact (p_num hD a b h).1
  · exact (one_num a b h).1
lemma QX_sc (X : Finset S) : SC (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) := SC.one.sub (PX_sc hD X)
lemma bF_site {x : S} {s s' : S → Loc} (h : (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) s s' ≠ 0) (z : S) : nup (s' z) = nup (s z) + if z = x then 1 else 0 := by
  unfold Local.bF at h; rw [emb_entry] at h
  split_ifs at h with hy
  · by_cases hz : z = x
    · subst hz
      have h4 : D.v4 (s' z) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
      have h2 : D.v2 (s z) ≠ 0 := fun e => h (by unfold kb; rw [e]; simp)
      rw [(hD.four _ h4).1, (hD.two _ h2).1, if_pos rfl]
    · rw [hy z hz, if_neg hz, add_zero]
  · exact absurd rfl h
end site

section flow
variable {s : FHG.Shape}
/-- divergence -/
def dv (φ : Bd s → ℤ) (x : s.V) : ℤ := (∑ e, if bsn e = x then φ e else 0) - (∑ e, if bfs e = x then φ e else 0)
/-- `c` is the divergence of a flow of size at most `k` inside `X` -/
def FW (X : Finset s.V) (k : ℕ) (c : s.V → ℤ) : Prop := ∃ φ : Bd s → ℤ, (∀ e, φ e ≠ 0 → bfs e ∈ X ∧ bsn e ∈ X) ∧ (∑ e, (φ e).natAbs) ≤ k ∧ ∀ x, dv φ x = c x
variable {X Y : Finset s.V} {k l : ℕ} {c c' : s.V → ℤ}
lemma FW.zero (h : ∀ x, c x = 0) : FW X k c := ⟨fun _ => 0, fun e h => absurd rfl h, by simp, fun x => by rw [h]; unfold dv; simp⟩
lemma FW.add (h : FW X k c) (h' : FW Y l c') : FW (X ∪ Y) (k + l) (fun x => c x + c' x) := by
  obtain ⟨φ, a1, a2, a3⟩ := h; obtain ⟨ψ, b1, b2, b3⟩ := h'
  refine ⟨fun e => φ e + ψ e, fun e he => ?_, ?_, fun x => ?_⟩
  · by_cases h0 : φ e = 0
    · have := b1 e fun h => he (by dsimp only; rw [h0, h, add_zero]); exact ⟨Finset.mem_union_right _ this.1, Finset.mem_union_right _ this.2⟩
    · have := a1 e h0; exact ⟨Finset.mem_union_left _ this.1, Finset.mem_union_left _ this.2⟩
  · refine (Finset.sum_le_sum fun e _ => Int.natAbs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]; omega
  · dsimp only; rw [← a3, ← b3]; unfold dv
    have : ∀ (p : Bd s → Prop) [DecidablePred p], (∑ e, if p e then φ e + ψ e else 0) = (∑ e, if p e then φ e else 0) + ∑ e, if p e then ψ e else 0 := fun p _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [this, this]; ring
lemma FW.neg (h : FW X k c) : FW X k (fun x => -c x) := by
  obtain ⟨φ, a1, a2, a3⟩ := h
  refine ⟨fun e => -φ e, fun e he => a1 e fun h => he (by dsimp only; rw [h, neg_zero]), by simpa using a2, fun x => ?_⟩
  dsimp only; rw [← a3]; unfold dv
  have : ∀ (p : Bd s → Prop) [DecidablePred p], (∑ e, if p e then -φ e else 0) = -∑ e, if p e then φ e else 0 := fun p _ => by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  rw [this, this]; ring
lemma FW.mono (h : FW X k c) (hX : X ⊆ Y) (hk : k ≤ l) : FW Y l c := by
  obtain ⟨φ, a1, a2, a3⟩ := h; exact ⟨φ, fun e he => ⟨hX (a1 e he).1, hX (a1 e he).2⟩, a2.trans hk, a3⟩
lemma FW.congr (h : FW X k c) (e : ∀ x, c x = c' x) : FW X k c' := by rwa [← funext e]
/-- unit flow over a bond, from `bsn` to `bfs` -/
lemma FW.bond (e : Bd s) : FW (Xe s e) 1 (fun x => (if x = bfs e then 1 else 0) - if x = bsn e then 1 else 0) := by
  refine ⟨fun e' => if e' = e then -1 else 0, fun e' he => ?_, ?_, fun x => ?_⟩
  · have : e' = e := by by_contra h; exact he (if_neg h)
    subst this; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · refine le_of_eq ((Finset.sum_eq_single e (fun e' _ h => by dsimp only; rw [if_neg h]; rfl) fun h => absurd (Finset.mem_univ _) h).trans ?_); dsimp only; rw [if_pos rfl]; rfl
  · unfold dv
    rw [Finset.sum_eq_single e (fun e' _ h => by dsimp only; rw [if_neg h, ite_self]) fun h => absurd (Finset.mem_univ _) h, Finset.sum_eq_single e (fun e' _ h => by dsimp only; rw [if_neg h, ite_self]) fun h => absurd (Finset.mem_univ _) h]
    simp only [if_true, eq_comm (a := x)]
    split_ifs <;> simp

/-- one layer -/
def F1 (X : Finset s.V) (k : ℕ) (A : M1 s) : Prop := ∀ a b, A a b ≠ 0 → FW X k fun x => (nup (a x) : ℤ) - nup (b x)
variable {A B : M1 s}
lemma F1.of_sc (h : SC A) : F1 X k A := fun a b hs => FW.zero fun x => by rw [h a b hs x, sub_self]
lemma F1.mono (h : F1 X k A) (hX : X ⊆ Y) (hk : k ≤ l) : F1 Y l A := fun a b hs => (h a b hs).mono hX hk
lemma F1.mul (h : F1 X k A) (h' : F1 Y l B) : F1 (X ∪ Y) (k + l) (A * B) := fun a b hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ((h _ _ (left_ne_zero_of_mul ht)).add (h' _ _ (right_ne_zero_of_mul ht))).congr fun x => by ring
lemma F1.scl (h : F1 X k A) (h' : SC B) : F1 X k (B * A) := by simpa using (F1.of_sc (X := X) (k := 0) h').mul h
lemma F1.scr (h : F1 X k A) (h' : SC B) : F1 X k (A * B) := by simpa using h.mul (F1.of_sc (X := X) (k := 0) h')
lemma F1.add (h : F1 X k A) (h' : F1 X k B) : F1 X k (A + B) := fun a b hs => by
  by_cases e : A a b = 0
  · exact h' a b fun e' => hs (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h a b e
lemma F1.smul (c : ℂ) (h : F1 X k A) : F1 X k (c • A) := fun a b hs => h a b fun e => hs (by rw [Matrix.smul_apply, e, smul_zero])
lemma F1.neg (h : F1 X k A) : F1 X k (-A) := fun a b hs => h a b fun e => hs (by rw [Matrix.neg_apply, e, neg_zero])
lemma F1.sub (h : F1 X k A) (h' : F1 X k B) : F1 X k (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma F1.zero : F1 X k (0 : M1 s) := fun a b hs => absurd rfl hs
lemma F1.sum {ι : Type*} (I : Finset ι) {A : ι → M1 s} (h : ∀ i, F1 X k (A i)) : F1 X k (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact F1.zero
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih
lemma F1.star (h : F1 X k A) : F1 X k Aᴴ := fun a b hs =>
  (h b a fun e => hs (by rw [conjTranspose_apply, e, star_zero])).neg.congr fun x => by ring
/-- two layers: the doubled count -/
def F2 (X : Finset s.V) (k : ℕ) (A : M2 s) : Prop := ∀ a b, A a b ≠ 0 → FW X k fun x => ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ)
variable {U V : M2 s}
lemma F2.mono (h : F2 X k U) (hX : X ⊆ Y) (hk : k ≤ l) : F2 Y l U := fun a b hs => (h a b hs).mono hX hk
lemma F2.mul (h : F2 X k U) (h' : F2 Y l V) : F2 (X ∪ Y) (k + l) (U * V) := fun a b hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ((h _ _ (left_ne_zero_of_mul ht)).add (h' _ _ (right_ne_zero_of_mul ht))).congr fun x => by ring
lemma F2.add (h : F2 X k U) (h' : F2 X k V) : F2 X k (U + V) := fun a b hs => by
  by_cases e : U a b = 0
  · exact h' a b fun e' => hs (by rw [Matrix.add_apply, e, e', add_zero])
  · exact h a b e
lemma F2.smul (c : ℂ) (h : F2 X k U) : F2 X k (c • U) := fun a b hs => h a b fun e => hs (by rw [Matrix.smul_apply, e, smul_zero])
lemma F2.neg (h : F2 X k U) : F2 X k (-U) := fun a b hs => h a b fun e => hs (by rw [Matrix.neg_apply, e, neg_zero])
lemma F2.sub (h : F2 X k U) (h' : F2 X k V) : F2 X k (U - V) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma F2.star (h : F2 X k U) : F2 X k Uᴴ := fun a b hs =>
  (h b a fun e => hs (by rw [conjTranspose_apply, e, star_zero])).neg.congr fun x => by ring
lemma F2.one : F2 X k (1 : M2 s) := fun a b hs => by
  have : a = b := by by_contra h; exact hs (one_apply_ne h)
  subst this; exact FW.zero fun x => sub_self _
lemma F2.zero : F2 X k (0 : M2 s) := fun a b hs => absurd rfl hs
lemma F1.l1 (h : F1 X k A) : F2 X k (l1 A) := fun a b hs => by
  have e : (_root_.FH.HI.l1 A) a b = A a.1 b.1 * (1 : M1 s) a.2 b.2 := rfl
  rw [e] at hs
  have q : a.2 = b.2 := by by_contra h; exact right_ne_zero_of_mul hs (one_apply_ne h)
  exact (h _ _ (left_ne_zero_of_mul hs)).congr fun x => by rw [q]; push_cast; ring
lemma F1.l2 (h : F1 X k A) : F2 X k (l2 A) := fun a b hs => by
  have e : (_root_.FH.HI.l2 A) a b = (1 : M1 s) a.1 b.1 * A a.2 b.2 := rfl
  rw [e] at hs
  have q : a.1 = b.1 := by by_contra h; exact left_ne_zero_of_mul hs (one_apply_ne h)
  exact (h _ _ (right_ne_zero_of_mul hs)).congr fun x => by rw [q]; push_cast; ring
lemma F1.two (h : F1 X k A) : F2 X k (two A) := h.l1.add h.l2
end flow

section assigned
variable {D : Local} (hD : D.Good) {s : FHG.Shape}
lemma Wh_f (a : At s) : F1 (XA s a) 1 (Wh D s a) := by
  unfold Wh
  refine F1.neg (F1.sum _ fun i => F1.sum _ fun j => F1.smul _ ?_)
  dsimp only
  have h : F1 (XA s a) 1 ((cOp (ord s) (bfs a.1) (i, a.2.1))ᴴ * cOp (ord s) (bsn a.1) (j, a.2.1)) := fun p q hs => by
    cases hσ : a.2.1
    · rw [hσ] at hs
      exact FW.zero fun x => by rw [hop_site hs x]; simp
    · rw [hσ] at hs
      exact (FW.bond a.1).congr fun x => by rw [hop_site hs x]; simp
  split_ifs
  · exact h
  · exact h.star
/-- flow and size of an assigned operator with `k` hops -/
def GA (k : ℕ) (A : As s) : Prop := F1 A.1 k A.2 ∧ (A.2 ≠ 0 → A.1.card ≤ k + 1)
lemma GA.br {k l : ℕ} {A B : As s} (h : GA k A) (h' : GA l B) : GA (k + l) (FH.PA.br s A B) := by
  by_cases hd : Disjoint A.1 B.1
  · have e : (FH.PA.br s A B).2 = 0 := if_pos hd
    exact ⟨by rw [e]; exact F1.zero, fun h => absurd e h⟩
  · have e : (FH.PA.br s A B).2 = A.2 * B.2 - B.2 * A.2 := if_neg hd
    refine ⟨?_, fun hn => ?_⟩
    · rw [e]
      refine (h.1.mul h'.1).sub ((h'.1.mul h.1).mono ?_ (by omega))
      show B.1 ∪ A.1 ⊆ A.1 ∪ B.1; rw [Finset.union_comm]
    · rw [e] at hn
      have a : A.2 ≠ 0 := fun z => hn (by rw [z, zero_mul, mul_zero, sub_zero])
      have b : B.2 ≠ 0 := fun z => hn (by rw [z, zero_mul, mul_zero, sub_zero])
      have c := Finset.card_union_add_card_inter A.1 B.1
      have : 0 < (A.1 ∩ B.1).card := Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hd)
      have := h.2 a; have := h'.2 b
      show (A.1 ∪ B.1).card ≤ _; omega
include hD
lemma offX_f {X Y : Finset s.V} {k : ℕ} {A : M1 s} (h : F1 Y k A) : F1 Y k (D.offX X A) :=
  ((h.scl (PX_sc hD X)).scr (QX_sc hD X)).add ((h.scl (QX_sc hD X)).scr (PX_sc hD X))
lemma SX_f {o : s.V → ℕ} {X Y : Finset s.V} {k : ℕ} {A : M1 s} (h : F1 Y k A) : F1 Y k (D.SX o X A) :=
  ((h.scl (RX_sc o X)).scr (PX_sc hD X)).sub ((h.scl (PX_sc hD X)).scr (RX_sc o X))
omit hD in
lemma XA_card (a : At s) : (XA s a).card ≤ 2 := Finset.card_le_two
lemma SA_g (a : At s) : GA 1 ((XA s a, SA D s a) : As s) := ⟨SX_f hD (Wh_f a), fun _ => XA_card a⟩
lemma A2_g (a a' : At s) : GA 2 (A2h D s a a') :=
  (SA_g hD a).br (l := 1) (B := (XA s a', Wh D s a' - (1/2:ℂ) • D.offX (XA s a') (Wh D s a'))) ⟨(Wh_f a').sub ((offX_f hD (Wh_f a')).smul _), fun _ => XA_card a'⟩
lemma S2_g (p : At s × At s) : GA 2 (S2h D s p) := by
  have h := A2_g hD p.1 p.2
  refine ⟨SX_f hD h.1, fun hn => h.2 fun z => hn ?_⟩
  show D.SX (ord s) (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2 = 0
  rw [z]; unfold Local.SX; simp
lemma nst_g (l1 : List (At s)) (l2 : List (At s × At s)) (A : As s) {k : ℕ} (h : GA k A) : GA (l1.length + 2 * l2.length + k) (nst D s A l1 l2) := by
  have a : ∀ (l : List (At s)) (A : As s) (k : ℕ), GA k A → GA (l.length + k) (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A) := fun l => by
    induction l with
    | nil => exact fun A k h => by simpa using h
    | cons x l ih =>
        intro A k h
        have := ih _ _ ((SA_g hD x).br h); rw [List.length_cons, show l.length + 1 + k = l.length + (1 + k) by ring]; exact this
  have b : ∀ (l : List (At s × At s)) (A : As s) (k : ℕ), GA k A → GA (2 * l.length + k) (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A) := fun l => by
    induction l with
    | nil => exact fun A k h => by simpa using h
    | cons x l ih =>
        intro A k h
        have := ih _ _ ((S2_g hD x).br h); rw [List.length_cons, show 2 * (l.length + 1) + k = 2 * l.length + (2 + k) by ring]; exact this
  have := b l2 _ _ (a l1 _ _ h)
  rw [show l1.length + 2 * l2.length + k = 2 * l2.length + (l1.length + k) by ring]; exact this
omit hD in
lemma GA.smul {k : ℕ} {A : As s} (h : GA k A) (c : ℂ) : GA k ((A.1, c • A.2) : As s) := ⟨h.1.smul c, fun hn => h.2 fun z => hn (by show c • A.2 = 0; rw [z, smul_zero])⟩
lemma ser1_g (a : At s) (l1 : List (At s)) (l2 : List (At s × At s)) : GA (l1.length + 2 * l2.length + 1) (ser1 D s a l1 l2) :=
  (nst_g hD l1 l2 (XA s a, Wh D s a - ((l1.length + 1 : ℕ) : ℂ)⁻¹ • D.offX (XA s a) (Wh D s a)) (k := 1) ⟨(Wh_f a).sub ((offX_f hD (Wh_f a)).smul _), fun _ => XA_card a⟩).smul _
lemma ser2_g (p : At s × At s) (l2 : List (At s × At s)) : GA (2 * (l2.length + 1)) (ser2 D s p l2) := by
  have h := A2_g hD p.1 p.2
  have h0 : GA 2 (((A2h D s p.1 p.2).1, D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2) : As s) := ⟨offX_f hD h.1, fun hn => h.2 fun z => hn (by
    show D.offX (A2h D s p.1 p.2).1 (A2h D s p.1 p.2).2 = 0
    rw [z]; unfold Local.offX; simp)⟩
  have := (nst_g hD [] l2 _ h0).smul (-((((l2.length + 1).factorial : ℕ) : ℂ)⁻¹))
  rw [show 2 * (l2.length + 1) = ([] : List (At s)).length + 2 * l2.length + 2 by simp; ring]; exact this
omit hD in
lemma F2.sc {X : Finset s.V} {k : ℕ} {U V : M2 s} (h : F2 X k U) (h' : F2 X 0 V) : F2 X k (V * U * V) := by
  have := (h'.mul h).mul h'; simpa using this
lemma PP_f (X Y : Finset s.V) : F2 Y 0 (PP D s X) := by
  have := (F1.of_sc (X := Y) (k := 0) (PX_sc hD X)).l1.mul (F1.of_sc (X := Y) (k := 0) (PX_sc hD X)).l2
  rw [Finset.union_self] at this; exact this
lemma QQ_f (X Y : Finset s.V) : F2 Y 0 (QQ' D s X) := F2.one.sub (PP_f hD X Y)
lemma Cxy_f (e : Bd s) : F2 (Xe s e) 1 (Cxy D (bsn e) (bfs e)) := by
  have key : ∀ {V W : M2 s} (c d : s.V → ℤ), (∀ a b, V a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = c x) → (∀ a b, W a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = d x) →
      ∀ a b, (V * W) a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = c x + d x := fun c d hc hd a b hs x => by
    rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have := hc _ _ (left_ne_zero_of_mul ht) x; have := hd _ _ (right_ne_zero_of_mul ht) x; omega
  have dn1 : ∀ (y : s.V) (a b), (_root_.FH.HI.l1 (D.bF y : M1 s)) a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = -(if x = y then 1 else 0) := fun y a b hs x => by
    have e : (_root_.FH.HI.l1 (D.bF y : M1 s)) a b = (D.bF y : M1 s) a.1 b.1 * (1 : M1 s) a.2 b.2 := rfl
    rw [e] at hs
    have q : a.2 = b.2 := by by_contra h; exact right_ne_zero_of_mul hs (one_apply_ne h)
    have := bF_site hD (left_ne_zero_of_mul hs) x
    rw [q, this]; push_cast; ring
  have dn2 : ∀ (y : s.V) (a b), (_root_.FH.HI.l2 (D.bF y : M1 s)) a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = -(if x = y then 1 else 0) := fun y a b hs x => by
    have e : (_root_.FH.HI.l2 (D.bF y : M1 s)) a b = (1 : M1 s) a.1 b.1 * (D.bF y : M1 s) a.2 b.2 := rfl
    rw [e] at hs
    have q : a.1 = b.1 := by by_contra h; exact left_ne_zero_of_mul hs (one_apply_ne h)
    have := bF_site hD (right_ne_zero_of_mul hs) x
    rw [q, this]; push_cast; ring
  have st : ∀ {V : M2 s} {c : s.V → ℤ}, (∀ a b, V a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = c x) →
      ∀ a b, Vᴴ a b ≠ 0 → ∀ x, ((nup (a.1 x) + nup (a.2 x) : ℕ) : ℤ) - (nup (b.1 x) + nup (b.2 x) : ℕ) = -c x := fun h a b hs x => by
    have := h b a (fun e => hs (by rw [conjTranspose_apply, e, star_zero])) x; omega
  unfold Cxy
  refine F2.add (fun a b hs => ?_) fun a b hs => ?_
  · exact (FW.bond e).neg.congr fun x => by rw [key _ _ (st (dn1 (bsn e))) (dn2 (bfs e)) a b hs x]; ring
  · exact (FW.bond e).neg.congr fun x => by rw [key _ _ (st (dn2 (bsn e))) (dn1 (bfs e)) a b hs x]; ring
lemma bb_f (e : Bd s) : F1 (Xe s e) 1 ((D.bF (bsn e))ᴴ * D.bF (bfs e) : M1 s) := fun a b hs => by
  rw [mul_apply] at hs; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have h1 := bF_site hD (fun e' => left_ne_zero_of_mul ht (by rw [conjTranspose_apply, e', star_zero]))
  have h2 := bF_site hD (right_ne_zero_of_mul ht)
  exact (FW.bond e).neg.congr fun x => by rw [h1 x, h2 x]; push_cast; ring
omit hD in
lemma qq_sc (x : s.V) : SC (qq x : M1 s) := prodEmb_sc _ fun y a b h => by
  split_ifs at h
  · have : a = b := by by_contra hc; exact h (diagonal_apply_ne _ hc)
    rw [this]
  · exact (one_num a b h).1
/-- not a pin -/
def Lt.np : Lt s → Prop | .inr (.inr (.inr (.inr (.inr (.inl _))))) => False | _ => True
/-- **flow and size for a letter that is not a pin** -/
theorem mat_f (ε : ℝ) (hor : Bool) (l : Lt s) (hl : Lt.np l) : F2 (l.X D) l.deg (l.mat D ε hor) ∧ (l.mat D ε hor ≠ 0 → (l.X D).card ≤ l.deg + 1) := by
  have q := fun X => QX_sc (S := s.V) hD X
  have t0 : ∀ {A : M1 s} (c : ℂ), c • tw2 s A ≠ 0 → A ≠ 0 := fun c h z => h (by
    have : tw2 s (0 : M1 s) = 0 := by
      show _root_.FH.HI.l1 (0 : M1 s) + _root_.FH.HI.l2 (0 : M1 s) = 0
      ext a b; show (0:ℂ) * _ + _ * 0 = 0; ring
    rw [z, this, smul_zero])
  rcases l with a | p | e | p | p | p | p | p
  · exact ⟨(((Wh_f a).scl (q _)).scr (q _)).two.smul _, fun _ => XA_card a⟩
  · have h := A2_g hD p.1 p.2
    exact ⟨((h.1.scl (q _)).scr (q _)).two.smul _, fun hn => h.2 fun z => t0 _ hn (by rw [z, mul_zero, zero_mul])⟩
  · refine ⟨(F1.of_sc (((q _).mul ((SC.one.smul _).add (((qq_sc _).add (qq_sc _)).smul _))).mul (q _))).two.smul _, fun _ => ?_⟩
    exact (Finset.card_le_two : (Xe s e).card ≤ 2).trans (by unfold Lt.deg; norm_num)
  · have h1 : F1 (Xe s p.1) 1 (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by split_ifs; exacts [bb_f hD _, (bb_f hD _).star]
    have r : ∀ Y : Finset s.V, F1 Y 0 (D.PX (Xe s p.1) : M1 s) := fun Y => F1.of_sc (PX_sc (S := s.V) hD (Xe s p.1))
    have m1 := h1.l1.mul (F2.one.sub (r (Xe s p.1)).l2)
    have m2 := h1.l2.mul (F2.one.sub (r (Xe s p.1)).l1)
    rw [Finset.union_self] at m1 m2
    exact ⟨((m1.add m2).smul _).mono (Finset.Subset.refl _) (by unfold Lt.deg; norm_num), fun _ => (Finset.card_le_two : (Xe s p.1).card ≤ 2).trans (by unfold Lt.deg; norm_num)⟩
  · refine ⟨?_, fun _ => (Finset.card_le_two : (Xe s p.1).card ≤ 2).trans (by unfold Lt.deg; norm_num)⟩
    show F2 (Xe s p.1) 2 (if p.1.1.2 = hor then _ else _)
    split_ifs
    · exact ((Cxy_f hD p.1).sc (QQ_f hD _ _)).mono (Finset.Subset.refl _) (by norm_num)
    · exact ((Cxy_f hD p.1).star.neg.sc (QQ_f hD _ _)).mono (Finset.Subset.refl _) (by norm_num)
    · exact F2.zero
  · exact hl.elim
  · have h := ser1_g hD p.1 p.2.1 p.2.2
    show F2 (ser1 D s p.1 p.2.1 p.2.2).1 (p.2.1.length + 2 * p.2.2.length + 1) (if 3 ≤ p.2.1.length + 2 * p.2.2.length + 1 then _ else (0 : M2 s)) ∧ ((if 3 ≤ p.2.1.length + 2 * p.2.2.length + 1 then _ else (0 : M2 s)) ≠ 0 → (ser1 D s p.1 p.2.1 p.2.2).1.card ≤ _)
    split_ifs
    · exact ⟨h.1.two.smul _, fun hn => h.2 (t0 _ hn)⟩
    · exact ⟨F2.zero, fun hn => absurd rfl hn⟩
  · have h := ser2_g hD p.1 p.2
    show F2 (ser2 D s p.1 p.2).1 (2 * (p.2.length + 1)) (if p.2.length = 0 then (0 : M2 s) else _) ∧ ((if p.2.length = 0 then (0 : M2 s) else _) ≠ 0 → (ser2 D s p.1 p.2).1.card ≤ _)
    split_ifs
    · exact ⟨F2.zero, fun hn => absurd rfl hn⟩
    · exact ⟨h.1.two.smul _, fun hn => h.2 (t0 _ hn)⟩
end assigned
end FH.R6
#print axioms FH.R6.mat_f
