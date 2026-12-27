/-
FH.HR_Cons (second encoding of Parts H, I): `Conserve` of FH.H_Chain is a theorem when `D.Good` (Lemma A.1):
`Ĥ` commutes with `N_↑`, `N_↓`, hence with `Q` and `S`.
-/
import FH.HR_Bridge
import FH.H_Chain

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HR
open FH.HI

section Gen
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- `A` commutes with the diagonal matrix of `f` -/
def CD (f : n → ℂ) (A : Matrix n n ℂ) : Prop := A * diagonal f = diagonal f * A
variable {f : n → ℂ} {A B : Matrix n n ℂ}
lemma CD.mul (hA : CD f A) (hB : CD f B) : CD f (A * B) := by
  unfold CD at *; rw [mul_assoc, hB, ← mul_assoc, hA, mul_assoc]
lemma CD.add (hA : CD f A) (hB : CD f B) : CD f (A + B) := by unfold CD at *; rw [add_mul, mul_add, hA, hB]
lemma CD.sub (hA : CD f A) (hB : CD f B) : CD f (A - B) := by unfold CD at *; rw [sub_mul, mul_sub, hA, hB]
lemma CD.neg (hA : CD f A) : CD f (-A) := by unfold CD at *; rw [neg_mul, mul_neg, hA]
lemma CD.smul (c : ℂ) (hA : CD f A) : CD f (c • A) := by unfold CD at *; rw [smul_mul_assoc, mul_smul_comm, hA]
lemma CD.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix n n ℂ} (h : ∀ i ∈ s, CD f (A i)) : CD f (∑ i ∈ s, A i) := by
  unfold CD at *; rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl h
lemma CD.one : CD f (1 : Matrix n n ℂ) := by unfold CD; rw [one_mul, mul_one]
lemma CD.zero : CD f (0 : Matrix n n ℂ) := by unfold CD; rw [zero_mul, mul_zero]
lemma CD.diag (g : n → ℂ) : CD f (diagonal g) := by
  unfold CD; rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
lemma CD.fcal (hA : CD f A) (g : ℝ → ℂ) : CD f (fcal A g) := by
  by_cases h : Herm A
  · exact fcal_comm h g hA
  · unfold FH.HI.fcal; rw [dif_neg h]; exact CD.zero
lemma CD.star (hf : ∀ i, star (f i) = f i) (hA : CD f A) : CD f Aᴴ := by
  unfold CD at *
  have := congrArg conjTranspose hA
  rw [conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose] at this
  rw [show Star.star f = f from funext hf] at this; exact this.symm
/-- entries: `A` commutes with `f` as soon as it only joins equal values -/
lemma CD.of_entry (h : ∀ i j, A i j ≠ 0 → f i = f j) : CD f A := by
  unfold CD; ext i j; rw [mul_diagonal, diagonal_mul]
  by_cases hz : A i j = 0
  · simp [hz]
  · rw [h i j hz, mul_comm]
lemma CD.entry (hA : CD f A) {i j : n} (h : A i j ≠ 0) : f i = f j := by
  have := congrFun (congrFun hA i) j
  rw [mul_diagonal, diagonal_mul, mul_comm] at this
  exact (mul_right_cancel₀ h this).symm
end Gen

/-! ## counts of one plaquette -/
lemma nup_upd (s : Loc) (j : ZMod 4) (σ : Bool) (h : s (j,σ) = true) :
    nup s = nup (Function.update s (j,σ) false) + (if σ then 1 else 0) := by
  revert h; cases σ
  · intro _; unfold nup; simp only [Bool.false_eq_true, if_false, add_zero]; congr 1
    ext i; simp
  · intro h; unfold nup
    have : (Finset.univ.filter fun i : ZMod 4 => Function.update s (j,true) false (i,true) = true)
        = (Finset.univ.filter fun i : ZMod 4 => s (i,true) = true).erase j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Function.update_apply, Prod.mk.injEq, and_true]
      by_cases hi : i = j <;> simp [hi]
    rw [this, Finset.card_erase_of_mem (by simp [h]), if_pos rfl]
    have : 0 < (Finset.univ.filter fun i : ZMod 4 => s (i,true) = true).card := Finset.card_pos.mpr ⟨j, by simp [h]⟩
    omega
lemma ndn_upd (s : Loc) (j : ZMod 4) (σ : Bool) (h : s (j,σ) = true) :
    ndn s = ndn (Function.update s (j,σ) false) + (if σ then 0 else 1) := by
  revert h; cases σ
  · intro h; unfold ndn
    have : (Finset.univ.filter fun i : ZMod 4 => Function.update s (j,false) false (i,false) = true)
        = (Finset.univ.filter fun i : ZMod 4 => s (i,false) = true).erase j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Function.update_apply, Prod.mk.injEq, and_true]
      by_cases hi : i = j <;> simp [hi]
    rw [this, Finset.card_erase_of_mem (by simp [h])]
    have : 0 < (Finset.univ.filter fun i : ZMod 4 => s (i,false) = true).card := Finset.card_pos.mpr ⟨j, by simp [h]⟩
    simp; omega
  · intro _; unfold ndn; simp only [if_true, add_zero]; congr 1
    ext i; simp [Function.update_apply]
lemma nocc_split (s : Loc) : nocc s = nup s + ndn s := by
  unfold nocc nup ndn
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => Fintype.sum_bool _

variable {S : Type} [Fintype S] [DecidableEq S]
lemma cnt_rem (f : Loc → ℕ) (s : S → Loc) (x : S) (m : LMode) :
    cnt f (rem s x m) + f (s x) = cnt f s + f (Function.update (s x) m false) := by
  unfold cnt rem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), ← Finset.add_sum_erase (s := Finset.univ) (a := x) (fun y => f (s y)) (Finset.mem_univ x)]
  rw [Finset.sum_congr rfl (g := fun y => f (s y)) (s₂ := Finset.univ.erase x)
    (fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)])]
  simp; ring

/-- the pair of counts -/
def cc2 (s : S → Loc) : ℕ × ℕ := (cnt nup s, cnt ndn s)
def d2 (σ : Bool) : ℕ × ℕ := if σ then (1,0) else (0,1)
lemma cOp_cnt {o : S → ℕ} {x : S} {m : LMode} {s s' : S → Loc} (h : cOp o x m s s' ≠ 0) : cc2 s' = cc2 s + d2 m.2 := by
  rw [cOp_entry] at h
  have h1 : s' x m = true ∧ s = rem s' x m := by by_contra hc; exact h (if_neg hc)
  have a := cnt_rem nup s' x m; have b := cnt_rem ndn s' x m
  have a' := nup_upd (s' x) m.1 m.2 h1.1; have b' := ndn_upd (s' x) m.1 m.2 h1.1
  unfold cc2 d2; rw [h1.2]
  cases hm : m.2 <;> rw [hm] at a' b' <;> simp only [Prod.mk.eta, ← hm, if_true, Bool.false_eq_true, if_false] at a a' b b' ⊢ <;>
    ext <;> simp [hm] at a a' b b' ⊢ <;> omega

/-- `A` joins only configurations with the same `N_↑` and `N_↓` -/
structure Cons (A : Matrix (S → Loc) (S → Loc) ℂ) : Prop where
  h : ∀ f : ℕ × ℕ → ℂ, CD (fun s => f (cc2 s)) A
lemma Cons.of_entry {A : Matrix (S → Loc) (S → Loc) ℂ} (h : ∀ s s', A s s' ≠ 0 → cc2 s = cc2 s') : Cons A :=
  ⟨fun f => CD.of_entry fun i j hij => by rw [h i j hij]⟩
lemma Cons.entry {A : Matrix (S → Loc) (S → Loc) ℂ} (h : Cons A) {s s' : S → Loc} (hs : A s s' ≠ 0) : cc2 s = cc2 s' := by
  have := (h.h fun p => if p = cc2 s then 1 else 0).entry hs
  simp only [if_true] at this
  by_contra hc; rw [if_neg (fun e => hc e.symm)] at this; exact one_ne_zero this
section clos
variable {A B : Matrix (S → Loc) (S → Loc) ℂ}
lemma Cons.mul (a : Cons A) (b : Cons B) : Cons (A * B) := ⟨fun f => (a.h f).mul (b.h f)⟩
lemma Cons.add (a : Cons A) (b : Cons B) : Cons (A + B) := ⟨fun f => (a.h f).add (b.h f)⟩
lemma Cons.sub (a : Cons A) (b : Cons B) : Cons (A - B) := ⟨fun f => (a.h f).sub (b.h f)⟩
lemma Cons.neg (a : Cons A) : Cons (-A) := ⟨fun f => (a.h f).neg⟩
lemma Cons.smul (c : ℂ) (a : Cons A) : Cons (c • A) := ⟨fun f => (a.h f).smul c⟩
lemma Cons.sum {ι : Type*} (s : Finset ι) {A : ι → Matrix (S → Loc) (S → Loc) ℂ} (h : ∀ i, Cons (A i)) : Cons (∑ i ∈ s, A i) :=
  ⟨fun f => CD.sum s fun i _ => (h i).h f⟩
lemma Cons.one : Cons (1 : Matrix (S → Loc) (S → Loc) ℂ) := ⟨fun _ => CD.one⟩
lemma Cons.zero : Cons (0 : Matrix (S → Loc) (S → Loc) ℂ) := ⟨fun _ => CD.zero⟩
lemma Cons.fcal (a : Cons A) (g : ℝ → ℂ) : Cons (fcal A g) := ⟨fun f => (a.h f).fcal g⟩
lemma Cons.star (a : Cons A) : Cons Aᴴ := Cons.of_entry fun s s' h =>
  (a.entry (s := s') (s' := s) (fun h0 => h (by rw [conjTranspose_apply, h0, star_zero]))).symm
end clos

lemma hop_cons (o : S → ℕ) (x y : S) (i j : ZMod 4) (σ : Bool) : Cons ((cOp o x (i,σ))ᴴ * cOp o y (j,σ)) := by
  refine Cons.of_entry fun s s' h => ?_
  rw [mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := cOp_cnt (left_ne_zero_of_mul ht |> fun h => by rw [conjTranspose_apply] at h; exact fun e => h (by rw [e, star_zero]))
  have h2 := cOp_cnt (right_ne_zero_of_mul ht)
  rw [h1, h2]

lemma hRaw_cons (o : S → ℕ) (x : S) : Cons (hRaw o x) := by
  unfold hRaw
  refine Cons.add (Cons.neg (Cons.sum _ fun j => Cons.sum _ fun σ => (hop_cons ..).add (hop_cons ..).star)) ?_
  exact Cons.smul _ (Cons.sum _ fun j => (hop_cons ..).mul (hop_cons ..))
lemma Wop_cons (o : S → ℕ) (r : ℝ) (x y : S) : Cons (Wop o r x y) := by
  unfold Wop
  exact Cons.neg (Cons.sum _ fun i => Cons.sum _ fun j => Cons.sum _ fun σ => Cons.smul _ ((hop_cons ..).add (hop_cons ..).star))
lemma diag_cons (f : (S → Loc) → ℂ) : Cons (diagonal f) := ⟨fun _ => CD.diag f⟩
lemma prodEmb_cons (O : S → Matrix Loc Loc ℂ) (h : ∀ x a b, O x a b ≠ 0 → nup a = nup b ∧ ndn a = ndn b) : Cons (prodEmb O) := by
  refine Cons.of_entry fun s s' hs => ?_
  have : ∀ x, O x (s x) (s' x) ≠ 0 := fun x => (Finset.prod_ne_zero_iff.mp hs) x (Finset.mem_univ x)
  unfold cc2 cnt
  rw [Finset.sum_congr rfl fun x _ => (h x _ _ (this x)).1, Finset.sum_congr rfl fun x _ => (h x _ _ (this x)).2]
lemma one_num (a b : Loc) (h : (1 : Matrix Loc Loc ℂ) a b ≠ 0) : nup a = nup b ∧ ndn a = ndn b := by
  have : a = b := by by_contra hc; exact h (one_apply_ne hc)
  rw [this]; exact ⟨rfl, rfl⟩

section D
variable {D : Local} (hD : D.Good)
include hD
lemma p_num (a b : Loc) (h : (kb D.v2 D.v2 + kb D.v4 D.v4) a b ≠ 0) : nup a = nup b ∧ ndn a = ndn b := by
  rw [Matrix.add_apply] at h; unfold kb at h
  by_cases h2 : D.v2 a ≠ 0 ∧ D.v2 b ≠ 0
  · have p := hD.two a h2.1; have q := hD.two b h2.2; omega
  · by_cases h4 : D.v4 a ≠ 0 ∧ D.v4 b ≠ 0
    · have p := hD.four a h4.1; have q := hD.four b h4.2; omega
    · exfalso; apply h
      have e2 : (D.v2 a : ℂ) * D.v2 b = 0 := by
        rw [not_and_or, not_not, not_not] at h2; rcases h2 with h | h <;> simp [h]
      have e4 : (D.v4 a : ℂ) * D.v4 b = 0 := by
        rw [not_and_or, not_not, not_not] at h4; rcases h4 with h | h <;> simp [h]
      rw [e2, e4, add_zero]
lemma PX_cons (X : Finset S) : Cons (D.PX X : Matrix (S → Loc) (S → Loc) ℂ) := by
  refine prodEmb_cons _ fun x a b h => ?_
  split_ifs at h with hx
  · exact p_num hD a b h
  · exact one_num a b h
lemma QX_cons (X : Finset S) : Cons (D.QX X : Matrix (S → Loc) (S → Loc) ℂ) := Cons.one.sub (PX_cons hD X)
omit hD in
lemma hx_cons (o : S → ℕ) (x : S) : Cons (D.hx o x) := by
  unfold Local.hx
  refine ((hRaw_cons o x).sub (Cons.one.smul _)).sub (Cons.smul _ (prodEmb_cons _ fun y a b h => ?_))
  split_ifs at h with hy
  · have : a = b := by by_contra hc; exact h (diagonal_apply_ne _ hc)
    rw [this]; exact ⟨rfl, rfl⟩
  · exact one_num a b h
omit hD in
lemma RX_cons (o : S → ℕ) (X : Finset S) : Cons (D.RX o X) := Cons.fcal (Cons.sum _ fun x => hx_cons o x) _
lemma SX_cons (o : S → ℕ) (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (hA : Cons A) : Cons (D.SX o X A) :=
  (((RX_cons o X).mul hA).mul (PX_cons hD X)).sub (((PX_cons hD X).mul hA).mul (RX_cons o X))
lemma offX_cons (X : Finset S) {A : Matrix (S → Loc) (S → Loc) ℂ} (hA : Cons A) : Cons (D.offX X A) :=
  (((PX_cons hD X).mul hA).mul (QX_cons hD X)).add (((QX_cons hD X).mul hA).mul (PX_cons hD X))
variable (L : ℕ) [NeZero L]
lemma S1e_cons (e : Link L) : Cons (S1e D L e) := SX_cons hD _ _ (Wop_cons _ _ _ _)
lemma S2_cons : Cons (S2 D L) := by
  unfold S2
  refine Cons.sum _ fun e => Cons.sum _ fun e' => ?_
  split_ifs
  · refine SX_cons hD _ _ ?_
    have b : Cons (We D L e' - (1/2:ℂ) • D.offX e'.set (We D L e')) :=
      (Wop_cons _ _ _ _).sub ((offX_cons hD _ (Wop_cons _ _ _ _)).smul _)
    exact ((S1e_cons hD L e).mul b).sub (b.mul (S1e_cons hD L e))
  · exact Cons.zero
lemma Urot_cons (ε : ℝ) : Cons (Urot D L ε) :=
  (((S2_cons hD L).smul _).smul _ |>.fcal _).mul ((((Cons.sum _ (S1e_cons hD L)).smul _).smul _).fcal _)
omit hD in
lemma Hel_cons (ε : ℝ) : Cons (Hel D L ε) :=
  (Cons.sum _ fun x => hRaw_cons _ x).add ((Cons.sum _ fun e => Wop_cons _ _ _ _).smul _)
omit hD in
lemma Qop_cons : Cons (Qop L) := diag_cons _
theorem Hhat_cons (ε : ℝ) : Cons (Hhat D L ε) := by
  unfold Hhat
  refine Cons.smul _ (Cons.sub (((Urot_cons hD L ε).mul (((Hel_cons L ε).sub (Cons.one.smul _)).sub ((Qop_cons L).smul _))).mul
    (Urot_cons hD L ε).star) (Cons.smul _ ((Cons.one.smul _).add ((Qop_cons L).smul _))))
theorem Hmu_cons (ε μ : ℝ) : Cons (Hmu D L ε μ) := (Hhat_cons hD L ε).sub ((Qop_cons L).smul _)
omit hD in
lemma Cons.commQ {A : FOp L} (h : Cons A) : A * Qop L = Qop L * A := by
  have := h.h fun p => ((((p.1 : ℝ) + p.2) / 2 - Nn L : ℝ) : ℂ)
  exact this
omit hD in
lemma Cons.commS {A : FOp L} (h : Cons A) : A * Sop L = Sop L * A := by
  have := h.h fun p => (((p.1 : ℝ) - p.2 : ℝ) : ℂ)
  exact this
/-- **`Conserve` holds.** -/
theorem conserve : Conserve D := fun L _ ε => ⟨(Hhat_cons hD L ε).commQ L, (Hhat_cons hD L ε).commS L⟩
end D
#print axioms conserve
end FH.HR
