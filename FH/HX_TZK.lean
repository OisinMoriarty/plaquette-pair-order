/-
FH.HX_TZK: a disjoint union of copies of a graph: the generator is the sum over the copies and the ground energy is additive (`gE_tile`). Used for Lemma G.1.
-/
import FH.HX_TZJ

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX FH.P

section tile2
variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
def Tc (T V : Type) : (T × V → Loc) ≃ (T → V → Loc) := Equiv.curry T V Loc
lemma Tc_ap (s : T × V → Loc) (t : T) (v : V) : Tc T V s t v = s (t, v) := rfl
/-- tile order: first the tile, then the order inside -/
def oXx (oV : V → ℕ) : T × V → ℕ := fun p => (Fintype.equivFin T p.1).1 * (Finset.univ.sup oV + 1) + oV p.2
lemma oXx_lt (oV : V → ℕ) (u t : T) (y x : V) : oXx oV (u, y) < oXx oV (t, x) ↔ (Fintype.equivFin T u < Fintype.equivFin T t) ∨ (u = t ∧ oV y < oV x) := by
  have a : oV y < Finset.univ.sup oV + 1 := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ y))
  have b : oV x < Finset.univ.sup oV + 1 := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
  unfold oXx; dsimp only
  set K := Finset.univ.sup oV + 1
  rcases lt_trichotomy (Fintype.equivFin T u) (Fintype.equivFin T t) with h | h | h
  · have h' : (Fintype.equivFin T u).1 + 1 ≤ (Fintype.equivFin T t).1 := h
    have := Nat.mul_le_mul_right K h'; rw [Nat.add_mul, Nat.one_mul] at this
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · have h2 := (Fintype.equivFin T).injective h; subst h2
    constructor
    · intro k; exact Or.inr ⟨rfl, by omega⟩
    · rintro (k | k)
      · exact absurd k (lt_irrefl _)
      · have := k.2; omega
  · have h' : (Fintype.equivFin T t).1 + 1 ≤ (Fintype.equivFin T u).1 := h
    have := Nat.mul_le_mul_right K h'; rw [Nat.add_mul, Nat.one_mul] at this
    constructor
    · intro k; omega
    · rintro (k | ⟨k, -⟩)
      · exact absurd k (lt_asymm h)
      · subst k; exact absurd h (lt_irrefl _)
lemma oXx_inj {oV : V → ℕ} (ho : Function.Injective oV) : Function.Injective (oXx (T := T) oV) := by
  rintro ⟨u, y⟩ ⟨t, x⟩ h
  have a := (oXx_lt oV u t y x).not.mp (by rw [h]; exact lt_irrefl _); have b := (oXx_lt oV t u x y).not.mp (by rw [h]; exact lt_irrefl _)
  push_neg at a b
  have e : u = t := (Fintype.equivFin T).injective (le_antisymm b.1 a.1)
  subst e; exact Prod.ext rfl (ho (le_antisymm (b.2 rfl) (a.2 rfl)))
/-- inclusion of the tile `t` -/
def tau (t : T) (A : Matrix (V → Loc) (V → Loc) ℂ) : Matrix (T × V → Loc) (T × V → Loc) ℂ := (HI.emb t A).submatrix (Tc T V) (Tc T V)
lemma tau_emb (t : T) (x : V) (O : Matrix Loc Loc ℂ) : tau t (HI.emb x O) = HI.emb (t, x) O := by
  ext s s'; unfold tau; rw [submatrix_apply, emb_entry, emb_entry, emb_entry]
  by_cases h : ∀ y : T × V, y ≠ (t, x) → s y = s' y
  · have k1 : ∀ u, u ≠ t → Tc T V s u = Tc T V s' u := fun u hu => funext fun w => h (u, w) fun e => hu (congrArg Prod.fst e)
    have k2 : ∀ w, w ≠ x → Tc T V s t w = Tc T V s' t w := fun w hw => h (t, w) fun e => hw (congrArg Prod.snd e)
    rw [if_pos h, if_pos k1, if_pos k2]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ u, u ≠ t → Tc T V s u = Tc T V s' u
    · rw [if_pos h1, if_neg]; intro h2; apply h; rintro ⟨u, w⟩ hy
      by_cases hu : u = t
      · subst hu; exact h2 w fun e => hy (by rw [e])
      · exact congrFun (h1 u hu) w
    · rw [if_neg h1]
lemma tau_mul (t : T) (A B : Matrix (V → Loc) (V → Loc) ℂ) : tau t (A * B) = tau t A * tau t B := by unfold tau; rw [← emb_mul, submatrix_mul_equiv]
lemma tau_star (t : T) (A : Matrix (V → Loc) (V → Loc) ℂ) : tau t Aᴴ = (tau t A)ᴴ := by unfold tau; rw [← emb_star, conjTranspose_submatrix]
lemma tau_diag (t : T) (d : (V → Loc) → ℂ) : tau t (diagonal d) = diagonal fun s : T × V → Loc => d (Tc T V s t) := by
  ext s s'; unfold tau; rw [submatrix_apply, emb_entry]
  by_cases h : s = s'
  · subst h; rw [if_pos fun _ _ => rfl, diagonal_apply_eq, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ h]; split_ifs with h1
    · rw [diagonal_apply_ne]; intro h2; apply h; apply (Tc T V).injective; funext u
      by_cases hu : u = t
      · rw [hu, h2]
      · exact h1 u hu
    · rfl
/-- the string of the earlier tiles -/
def Jt (t : T) : Matrix (T × V → Loc) (T × V → Loc) ℂ := diagonal fun s => ∏ u : T, if Fintype.equivFin T u < Fintype.equivFin T t then ∏ y : V, sgn (nocc (s (u, y))) else 1
lemma Jt_star (t : T) : (Jt t : Matrix (T × V → Loc) (T × V → Loc) ℂ)ᴴ = Jt t := by
  unfold Jt; rw [diagonal_conjTranspose]; congr 1; funext s
  rw [Pi.star_apply, star_prod]; refine Finset.prod_congr rfl fun u _ => ?_
  split_ifs
  · rw [star_prod]; exact Finset.prod_congr rfl fun y _ => by simp [sgn]
  · simp
lemma Jt_sq (t : T) : (Jt t : Matrix (T × V → Loc) (T × V → Loc) ℂ) * Jt t = 1 := by
  unfold Jt; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext s
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun u _ => ?_
  split_ifs
  · rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun y _ => sgn_sq _
  · simp
lemma Jt_comm (t : T) (A : Matrix (V → Loc) (V → Loc) ℂ) : Jt t * tau t A = tau t A * Jt t := by
  ext s s'; unfold Jt tau; rw [diagonal_mul, mul_diagonal, submatrix_apply, emb_entry]
  split_ifs with h
  · rw [mul_comm]; congr 1; refine Finset.prod_congr rfl fun u _ => ?_
    split_ifs with hu
    · have : u ≠ t := fun e => by rw [e] at hu; exact lt_irrefl _ hu
      exact Finset.prod_congr rfl fun y _ => by rw [← Tc_ap s, ← Tc_ap s', h u this]
    · rfl
  · simp
lemma tau_c (oV : V → ℕ) (t : T) (x : V) (m : LMode) : cOp (oXx oV) (t, x) m = Jt t * tau t (cOp oV x m) := by
  unfold cOp; rw [tau_mul, tau_emb, ← mul_assoc]; congr 1
  rw [tau_diag]; unfold Jt; rw [diagonal_mul_diagonal]; congr 1; funext s
  rw [Fintype.prod_prod_type]
  have e : ∏ y : V, (if oV y < oV x then sgn (nocc (Tc T V s t y)) else 1) = ∏ u : T, if u = t then ∏ y : V, (if oV y < oV x then sgn (nocc (s (u, y))) else 1) else 1 := by
    rw [Finset.prod_ite_eq' Finset.univ t, if_pos (Finset.mem_univ _)]; rfl
  rw [e, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun u _ => ?_
  by_cases h1 : Fintype.equivFin T u < Fintype.equivFin T t
  · have : u ≠ t := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    rw [if_pos h1, if_neg this, mul_one]; exact Finset.prod_congr rfl fun y _ => by rw [if_pos ((oXx_lt oV u t y x).mpr (Or.inl h1))]
  · rw [if_neg h1, one_mul]
    by_cases h2 : u = t
    · rw [if_pos h2]; refine Finset.prod_congr rfl fun y _ => ?_
      have : oXx oV (u, y) < oXx oV (t, x) ↔ oV y < oV x := by rw [oXx_lt]; exact ⟨fun k => k.elim (fun k => absurd k h1) fun k => k.2, fun k => Or.inr ⟨h2, k⟩⟩
      simp only [this]
    · rw [if_neg h2]; exact Finset.prod_eq_one fun y _ => if_neg fun k => ((oXx_lt oV u t y x).mp k).elim h1 fun k => h2 k.1
lemma tau_one (t : T) : tau t (1 : Matrix (V → Loc) (V → Loc) ℂ) = 1 := by unfold tau; rw [emb_one, submatrix_one_equiv]
lemma tp_tau (oV : V → ℕ) (t : T) : Tp oV (oXx oV) (fun v => (t, v)) (tau t) where
  inj := fun a b h => congrArg Prod.snd h
  add A B := by unfold tau; rw [emb_add]; rfl
  mul := tau_mul t
  smul c A := by unfold tau; rw [emb_smul]; rfl
  one := tau_one t
  star := tau_star t
  fc A hA f := by
    have w1 : tau t (eU A hA) * (tau t (eU A hA))ᴴ = 1 := by rw [← tau_star, ← tau_mul, eU_mul, tau_one]
    rw [fcal_W (A := tau t A) w1 (mul_eq_one_comm.mp w1) (d := fun s => eE A hA (Tc T V s t)) (by
      nth_rewrite 1 [eU_spec A hA]; rw [tau_mul, tau_mul, tau_diag, tau_star]) f, fcal_def hA, tau_mul, tau_mul, tau_diag, tau_star]
  hop x y m k := by
    rw [tau_c, tau_c, conjTranspose_mul, Jt_star, tau_mul, tau_star]
    calc _ = (tau t (cOp oV x m))ᴴ * 1 * tau t (cOp oV y k) := by rw [mul_one]
      _ = _ := by rw [← Jt_sq t]; simp only [mul_assoc]
  em O _ x := tau_emb t x O
/-! ### the generator -/
def Om (T : Type) [Fintype T] [DecidableEq T] (A : Matrix (V → Loc) (V → Loc) ℂ) : Matrix (T × V → Loc) (T × V → Loc) ℂ := (prodEmb fun _ : T => A).submatrix (Tc T V) (Tc T V)
lemma tau_comm {t t' : T} (h : t ≠ t') (A B : Matrix (V → Loc) (V → Loc) ℂ) : tau t A * tau t' B = tau t' B * tau t A := by
  unfold tau; rw [submatrix_mul_equiv, submatrix_mul_equiv, emb_comm h]
lemma E_Om {oV : V → ℕ} {X : Matrix (V → Loc) (V → Loc) ℂ} (hX : Skew X) : E (∑ t : T, tau t X) = Om T (E X) := by
  have key : ∀ s : Finset T, E (∑ t ∈ s, tau t X) = (prodEmb fun t : T => if t ∈ s then E X else 1).submatrix (Tc T V) (Tc T V) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finset.notMem_empty, if_false]; rw [E_zero, prodEmb_one, submatrix_one_equiv]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, FH.P.E_add (by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun t ht => tau_comm (fun e => ha (by first | (rw [e]; exact ht) | (rw [← e]; exact ht))) _ _), ih, ← (tp_tau oV a).exS hX]
      unfold tau; rw [submatrix_mul_equiv]; unfold HI.emb; rw [prodEmb_mul]; congr 2; funext t
      by_cases h : t = a
      · subst h; rw [if_pos rfl, if_neg ha, if_pos (Finset.mem_insert_self _ _), mul_one]
      · rw [if_neg h, one_mul]; simp only [Finset.mem_insert, h, false_or]
  rw [key]; simp only [Finset.mem_univ, if_true]; rfl
lemma Om_tau {A B : Matrix (V → Loc) (V → Loc) ℂ} (h : A * B = 1) (t : T) (X : Matrix (V → Loc) (V → Loc) ℂ) : Om T A * tau t X * Om T B = tau t (A * X * B) := by
  unfold Om tau; rw [submatrix_mul_equiv, submatrix_mul_equiv]; unfold HI.emb; rw [prodEmb_mul, prodEmb_mul]; congr 2; funext u
  by_cases k : u = t
  · rw [if_pos k, if_pos k]
  · rw [if_neg k, if_neg k, mul_one, h]
variable {D : Local} (hD : D.Good) {I : Type} [Fintype I]
/-- the edges of the union -/
def fT (T : Type) (f : I → V) : T × I → T × V := fun p => (p.1, f p.2)
lemma gUV (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (fs sn : I → S) (ε : ℝ) : gU D o fs sn z0 ε * gV D o fs sn z0 ε = 1 := mul_eq_one_comm.mp (gU_gV ε)
include hD
set_option maxHeartbeats 1600000 in
theorem gK_tile (oV : V → ℕ) (fs sn : I → V) (ε μ u γ : ℝ) :
    gK D (oXx oV) (fT T fs) (fT T sn) ε μ u γ = (∑ t : T, HI.emb t (gK D oV fs sn ε μ u γ)).submatrix (Tc T V) (Tc T V) := by
  have h := fun t : T => tp_tau oV t
  have e0 : (∑ t : T, HI.emb t (gK D oV fs sn ε μ u γ)).submatrix (Tc T V) (Tc T V) = ∑ t : T, tau t (gK D oV fs sn ε μ u γ) := sub_sum _ _ _
  rw [e0]
  have s1 : gS1 D (oXx oV) (fT T fs) (fT T sn) z0 = ∑ t : T, tau t (gS1 D oV fs sn z0) := by
    unfold gS1; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [(h t).sum]; exact Finset.sum_congr rfl fun e _ => ((h t).gS1e hD fs sn e).symm
  have s2 : gS2 D (oXx oV) (fT T fs) (fT T sn) z0 = ∑ t : T, tau t (gS2 D oV fs sn z0) := by
    rw [gS2_s2, gS2_s2, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [(h t).sum]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [(h t).sum, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · exact Finset.sum_congr rfl fun e' _ => ((h t).s2 hD fs sn e e').symm
    · intro t' _ ht; refine Finset.sum_eq_zero fun e' _ => if_neg ?_
      rintro ⟨y, hy⟩; rw [Finset.mem_inter] at hy
      have a : y.1 = t := by have := hy.1; unfold gs2 fT at this; rw [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with e | e <;> rw [e]
      have b : y.1 = t' := by have := hy.2; unfold gs2 fT at this; rw [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with e | e <;> rw [e]
      exact ht (b.symm.trans a)
    · intro k; exact absurd (Finset.mem_univ _) k
  have k1 := (skS1 D oV fs sn).rsmul ε; have k2 := (skS2 D oV fs sn).rsmul (ε^2)
  have n1 : Skew (-((ε:ℂ) • gS1 D oV fs sn z0)) := by unfold Skew at k1 ⊢; rw [conjTranspose_neg, k1]
  have n2 : Skew (-(((ε^2:ℝ):ℂ) • gS2 D oV fs sn z0)) := by unfold Skew at k2 ⊢; rw [conjTranspose_neg, k2]
  have m1 : (ε:ℂ) • gS1 D (oXx oV) (fT T fs) (fT T sn) z0 = ∑ t : T, tau t ((ε:ℂ) • gS1 D oV fs sn z0) := by rw [s1, Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ => ((h t).smul _ _).symm
  have m2 : ((ε^2:ℝ):ℂ) • gS2 D (oXx oV) (fT T fs) (fT T sn) z0 = ∑ t : T, tau t (((ε^2:ℝ):ℂ) • gS2 D oV fs sn z0) := by rw [s2, Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ => ((h t).smul _ _).symm
  have omm : ∀ A B : Matrix (V → Loc) (V → Loc) ℂ, Om T A * Om T B = Om T (A * B) := fun A B => by unfold Om; rw [submatrix_mul_equiv, prodEmb_mul]
  have hU : gU D (oXx oV) (fT T fs) (fT T sn) z0 ε = Om T (gU D oV fs sn z0 ε) := by unfold gU; rw [m1, m2, E_Om (oV := oV) k1, E_Om (oV := oV) k2, omm]
  have hV : gV D (oXx oV) (fT T fs) (fT T sn) z0 ε = Om T (gV D oV fs sn z0 ε) := by
    unfold gV; rw [m1, m2, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.sum_congr rfl fun t _ => ((h t).neg _).symm, Finset.sum_congr rfl fun t _ => ((h t).neg _).symm, E_Om (oV := oV) n1, E_Om (oV := oV) n2, omm]
  have qq' : ∀ (t : T) x, tau t (qq x : Matrix (V → Loc) (V → Loc) ℂ) = qq (t, x) := fun t x => (h t).em _ (ev_diag _) x
  have hh : gHel D (oXx oV) (fT T fs) (fT T sn) z0 ε = ∑ t : T, tau t (gHel D oV fs sn z0 ε) := by
    unfold gHel; simp only [(h _).add, (h _).sum, (h _).smul, (h _).hx, (h _).gW]; rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.smul_sum]; rfl
  have hp : (gPhi D (fT T fs) (fT T sn) : Matrix (T × V → Loc) (T × V → Loc) ℂ) = ∑ t : T, tau t (gPhi D fs sn) := by
    unfold gPhi; simp only [(h _).sum, (h _).add, (h _).smul, (h _).one, qq']; rw [Fintype.sum_prod_type]; rfl
  have hb : (pins D : Matrix (T × V → Loc) (T × V → Loc) ℂ) = ∑ t : T, tau t (pins D) := by
    have : ∀ (t : T) x, tau t (D.bF x) = D.bF (t, x) := fun t x => (h t).em _ (ev_kb hD false true) x
    unfold pins; simp only [(h _).sum, (h _).add, (h _).star, this]; rw [Fintype.sum_prod_type]
  have hf : (∑ x : T × V, HI.emb x (fl μ u) : Matrix (T × V → Loc) (T × V → Loc) ℂ) = ∑ t : T, tau t (∑ x : V, HI.emb x (fl μ u)) := by
    simp only [(h _).sum, tau_emb]; rw [Fintype.sum_prod_type]
  have hH : gH D (oXx oV) (fT T fs) (fT T sn) z0 ε = ∑ t : T, tau t (gH D oV fs sn z0 ε) := by
    unfold gH; rw [hU, hV, hh, hp, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Om_tau (gUV D oV fs sn ε), (h t).smul, (h t).sub, (h t).smul]
  unfold gK; rw [hH, hf, hb]; simp only [(h _).sub, (h _).add, (h _).smul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]
omit hD in
lemma gK_h (D : Local) {S : Type} [Fintype S] [DecidableEq S] (o : S → ℕ) (fs sn : I → S) (ε μ u γ : ℝ) : Herm (gK D o fs sn ε μ u γ) := by
  have hH : Herm (gH D o fs sn z0 ε) := by unfold Herm; rw [gH_star]; congr 1; funext e; simp
  have hf : ∀ x : S, Herm (HI.emb x (fl μ u) : Matrix (S → Loc) (S → Loc) ℂ) := fun x => by unfold Herm; rw [emb_star]; congr 1; exact herm_diag _
  have hp : Herm (pins D : Matrix (S → Loc) (S → Loc) ℂ) := Herm.sum _ fun x => by unfold Herm; rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  exact (hH.add (Herm.sum _ hf)).sub (hp.rsmul γ)
/-- **the ground energy of a union of copies** -/
theorem gE_tile (oV : V → ℕ) (fs sn : I → V) (ε μ u γ : ℝ) : gE D (oXx oV) (fT T fs) (fT T sn) ε μ u γ = Fintype.card T * gE D oV fs sn ε μ u γ := by
  haveI : Nonempty (V → Loc) := ⟨fun _ _ => false⟩
  haveI : Nonempty (T → V → Loc) := ⟨fun _ _ _ => false⟩
  have hK := gK_h D oV fs sn ε μ u γ
  unfold gE; rw [gK_tile hD, gs_sub]
  set A := gK D oV fs sn ε μ u γ
  have hS : Herm (∑ t : T, HI.emb t A) := by unfold Herm; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun t _ => by rw [emb_star, show Aᴴ = A from hK]
  refine le_antisymm ?_ (gs_ge_of hS fun v hv => ?_)
  · rcases Nat.eq_zero_or_pos (Fintype.card T) with h0 | h0
    · haveI := Fintype.card_eq_zero_iff.mp h0
      rw [h0, Nat.cast_zero, zero_mul]
      let v : Vec (T → V → Loc) := WithLp.toLp 2 (Pi.single (Classical.arbitrary _) 1)
      have nv : ‖v‖ = 1 := by have := EuclideanSpace.norm_single (𝕜 := ℂ) (Classical.arbitrary (T → V → Loc)) 1; rw [norm_one] at this; exact this
      have := gs_le (∑ t : T, HI.emb t A) v nv
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this ⊢; refine this.trans (le_of_eq ?_); simp [ev, act]
    · have c0 : (0:ℝ) < Fintype.card T := by exact_mod_cast h0
      rw [← div_le_iff₀' c0]
      refine gs_ge_of hK fun ψ hψ => ?_
      rw [div_le_iff₀' c0]
      have := gs_le (∑ t : T, HI.emb t A) (pvc fun _ : T => ψ) (pvc_n hψ)
      rw [ev_sum'] at this; simp only [pvc_emb hψ] at this
      rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at this
  · rw [ev_sum', Complex.re_sum]
    have := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => emb_ge hK t v
    rwa [hv, one_pow, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at this
end tile2
end FH.HX.Pm
#print axioms FH.HX.Pm.gE_tile
