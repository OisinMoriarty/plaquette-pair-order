/-
FH.HX_TZG: Theorem G.4, sector form (G5) on every shape: square tori (from `torus_LB`), open rectangles (tiling a large torus with
product states), other even tori (the wrap edges).
-/
import FH.HX_TZF

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

/-! ## Reindexing -/
section re
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (σ : n ≃ m)
def mv (v : Vec n) : Vec m := WithLp.toLp 2 fun i => v (σ.symm i)
def mb (v : Vec m) : Vec n := WithLp.toLp 2 fun i => v (σ i)
lemma mv_mb (v : Vec m) : mv σ (mb σ v) = v := by ext i; show v (σ (σ.symm i)) = _; rw [Equiv.apply_symm_apply]
lemma mv_act (A : Matrix m m ℂ) (v : Vec n) : mv σ (act (A.submatrix σ σ) v) = act A (mv σ v) := by
  ext i; show act (A.submatrix σ σ) v (σ.symm i) = _
  rw [act_apply, act_apply, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  show A (σ (σ.symm i)) (σ j) * v j = A i (σ j) * v (σ.symm (σ j)); rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
lemma mv_inner (v w : Vec n) : (Inner.inner ℂ (mv σ v) (mv σ w) : ℂ) = Inner.inner ℂ v w := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  show Inner.inner ℂ (v (σ.symm (σ j))) (w (σ.symm (σ j))) = _; rw [Equiv.symm_apply_apply]
lemma mv_norm (v : Vec n) : ‖mv σ v‖ = ‖v‖ := by
  have := mv_inner σ v v; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast this)
lemma mv_ev (A : Matrix m m ℂ) (v : Vec n) : ev v (A.submatrix σ σ) = ev (mv σ v) A := by unfold ev; rw [← mv_act, mv_inner]
lemma mv_smul (c : ℂ) (v : Vec n) : mv σ (c • v) = c • mv σ v := rfl
lemma gs_sub (A : Matrix m m ℂ) : gs (A.submatrix σ σ) = gs A := by
  unfold gs; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨mv σ v, by rw [mv_norm, hv], by rw [mv_ev]⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨mb σ v, by rw [← mv_norm σ, mv_mb, hv], by rw [mv_ev, mv_mb]⟩
end re

section SBs
variable {S S' : Type} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
/-- the sector bound (G5) -/
def SB (nb : S → Bool → Option S) (c D : ℝ) : Prop := ∀ (v : Vec (S → Bool)) (y : ℝ), act (nG S) v = (y:ℂ) • v →
  (gs (HN nb) + c * (y - Fintype.card S / 2)^2 / Fintype.card S - D) * ‖v‖^2 ≤ (ev v (HN nb)).re
def ar (e : S ≃ S') : (S → Bool) ≃ (S' → Bool) := Equiv.arrowCongr e (Equiv.refl _)
/-- pull back of a graph -/
def pb (e : S ≃ S') (nb : S' → Bool → Option S') : S → Bool → Option S := fun x j => (nb (e x) j).map e.symm
lemma bg_ar (e : S ≃ S') (x : S) : bg x = (bg (e x)).submatrix (ar e) (ar e) := by
  ext s s'; rw [submatrix_apply]; unfold bg; rw [emb_ap, emb_ap]
  have a : ∀ (s : S → Bool) x, ar e s (e x) = s x := fun s x => by show s (e.symm (e x)) = _; rw [Equiv.symm_apply_apply]
  have : (∀ y, y ≠ e x → ar e s y = ar e s' y) ↔ ∀ y, y ≠ x → s y = s' y := by
    constructor
    · intro h y hy; have := h (e y) (e.injective.ne hy); rwa [a, a] at this
    · intro h y hy; obtain ⟨z, rfl⟩ := e.surjective y; rw [a, a]; exact h z fun h' => hy (by rw [h'])
  simp only [this, a]
lemma sub_sum {ι m n : Type} (s : Finset ι) (F : ι → Matrix m m ℂ) (σ : n → m) : (∑ i ∈ s, F i).submatrix σ σ = ∑ i ∈ s, (F i).submatrix σ σ := by
  ext a b; simp only [submatrix_apply, Matrix.sum_apply]
lemma XX_ar (e : S ≃ S') (x y : S) : XX x y = (XX (e x) (e y)).submatrix (ar e) (ar e) := by
  unfold XX; rw [bg_ar e x, bg_ar e y, conjTranspose_submatrix, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
lemma nG_ar (e : S ≃ S') : nG S = (nG S').submatrix (ar e) (ar e) := by
  unfold nG; rw [sub_sum, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun x _ => by rw [bg_ar e x, conjTranspose_submatrix, submatrix_mul_equiv]
lemma HN_pb (e : S ≃ S') (nb : S' → Bool → Option S') : HN (pb e nb) = (HN nb).submatrix (ar e) (ar e) := by
  unfold HN; rw [show ∀ (c : ℂ) (M : Matrix (S' → Bool) (S' → Bool) ℂ), (c • M).submatrix (ar e) (ar e) = c • M.submatrix (ar e) (ar e) from fun _ _ => rfl, sub_sum]
  congr 1; rw [← Equiv.sum_comp (Equiv.prodCongr e (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (match (nb (e p.1) p.2).map e.symm with | some y => XX p.1 y | none => 0) = Matrix.submatrix (match nb (e p.1) p.2 with | some y => XX (e p.1) y | none => 0) (ar e) (ar e)
  cases nb (e p.1) p.2 with
  | none => rfl
  | some y => show XX p.1 (e.symm y) = _; rw [XX_ar e, Equiv.apply_symm_apply]
lemma SB_pb (e : S ≃ S') {nb : S' → Bool → Option S'} {c D : ℝ} (h : SB nb c D) : SB (pb e nb) c D := fun v y hv => by
  have := h (mv (ar e) v) y (by rw [← mv_act, ← nG_ar, hv]; rfl)
  rw [HN_pb, gs_sub, mv_ev, Fintype.card_congr e, ← mv_norm (ar e) v]; exact this
/-- a change of the edges -/
lemma SB_edge {nb nb' : S → Bool → Option S} {c D : ℝ} (h : SB nb c D) (hs : ∀ x j y, nb x j = some y → nb' x j = some y) :
    SB nb' c (D + 2 * miss nb) := fun v y hv => by
  have e : HN nb' = HN nb + (-(1/2:ℂ)) • ∑ p : S × Bool, (match nb p.1 p.2, nb' p.1 p.2 with | none, some y => XX p.1 y | _, _ => 0) := by
    unfold HN; rw [← smul_add, ← Finset.sum_add_distrib]; congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    cases h1 : nb p.1 p.2 with
    | some y => rw [hs _ _ _ h1]; dsimp only; rw [add_zero]
    | none => cases h2 : nb' p.1 p.2 with
      | some y => dsimp only; rw [zero_add]
      | none => dsimp only; rw [zero_add]
  have k : ∀ w : Vec (S → Bool), |(ev w (HN nb')).re - (ev w (HN nb)).re| ≤ miss nb * ‖w‖^2 := fun w => by
    rw [e, ev_add', ev_smul', ev_sum', Complex.add_re, add_sub_cancel_left]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show ‖(-(1/2:ℂ))‖ = 1/2 by norm_num]
    have b : ∀ p : S × Bool, ‖ev w (match nb p.1 p.2, nb' p.1 p.2 with | none, some y => XX p.1 y | _, _ => 0)‖ ≤ (if nb p.1 p.2 = none then 1 else 0) * (2 * ‖w‖^2) := fun p => by
      have z : ‖ev w (0 : Matrix (S → Bool) (S → Bool) ℂ)‖ = 0 := by simp [ev, act]
      cases h1 : nb p.1 p.2 with
      | some y => dsimp only; rw [z]; simp
      | none => rw [if_pos rfl, one_mul]; cases h2 : nb' p.1 p.2 with
        | some y => dsimp only; exact (ev_opN w _).trans (mul_le_mul_of_nonneg_right (XX_le _ _) (sq_nonneg _))
        | none => dsimp only; rw [z]; positivity
    have := (norm_sum_le Finset.univ fun p : S × Bool => ev w (match nb p.1 p.2, nb' p.1 p.2 with | none, some y => XX p.1 y | _, _ => 0)).trans (Finset.sum_le_sum fun p _ => b p)
    rw [← Finset.sum_mul] at this
    have q : (∑ p : S × Bool, (if nb p.1 p.2 = none then (1:ℝ) else 0)) = miss nb := by unfold miss; rw [Finset.card_filter]; push_cast; rfl
    rw [q] at this; linarith
  have g : gs (HN nb') ≤ gs (HN nb) + miss nb := by
    have : gs (HN nb') - miss nb ≤ gs (HN nb) := gs_ge_of (HN_h nb) fun w hw => by
      have a := gs_le (HN nb') w hw; have b := abs_le.mp (k w); rw [hw] at b; linarith [b.1, b.2]
    linarith
  have a := h v y hv; have b := (abs_le.mp (k v)).1
  have g' := mul_le_mul_of_nonneg_right g (sq_nonneg ‖v‖)
  nlinarith
end SBs

/-! ## Tiling -/
section tile
variable {T V : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
lemma nG_T : nG (T × V) = (∑ t : T, emb t (nG V) : Matrix (T → V → Bool) (T → V → Bool) ℂ).submatrix (Tb V T) (Tb V T) := by
  have es : ∀ (t : T) {ι : Type} (s : Finset ι) (F : ι → Matrix (V → Bool) (V → Bool) ℂ), (emb t (∑ i ∈ s, F i) : Matrix (T → V → Bool) (T → V → Bool) ℂ) = ∑ i ∈ s, emb t (F i) := fun t ι s F => by
    ext x y; rw [Matrix.sum_apply, emb_entry]; split_ifs with h
    · rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [emb_entry, if_pos h]
    · exact (Finset.sum_eq_zero fun i _ => by rw [emb_entry, if_neg h]).symm
  unfold nG; rw [Fintype.sum_prod_type, sub_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [es, sub_sum]; refine Finset.sum_congr rfl fun v _ => ?_
  rw [bg_T, conjTranspose_submatrix, submatrix_mul_equiv, ← emb_mul, emb_star]
lemma act_sum' {ι n : Type} [Fintype n] [DecidableEq n] (s : Finset ι) (A : ι → Matrix n n ℂ) (v : Vec n) : act (∑ i ∈ s, A i) v = ∑ i ∈ s, act (A i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, act_add, ih]
lemma pvc_nG {ψ : Vec (V → Bool)} {y : ℝ} (hy : act (nG V) ψ = (y:ℂ) • ψ) :
    act (∑ t : T, emb t (nG V)) (pvc fun _ : T => ψ) = ((Fintype.card T * y : ℝ):ℂ) • pvc fun _ : T => ψ := by
  have a : ∀ t : T, act (emb t (nG V)) (pvc fun _ : T => ψ) = (y:ℂ) • pvc fun _ : T => ψ := fun t => by
    unfold emb; rw [pvc_act]; ext σ
    show ∏ u, act (if u = t then nG V else 1) ψ (σ u) = (y:ℂ) * ∏ u, ψ (σ u)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), ← Finset.mul_prod_erase _ (fun u => ψ (σ u)) (Finset.mem_univ t), if_pos rfl, hy, ← mul_assoc]
    congr 1; exact Finset.prod_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu), act_one]
  rw [act_sum']; simp only [a]; rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; push_cast; rfl
/-- **a tile inherits the bound** -/
theorem SB_tile [Nonempty T] [Nonempty V] {nbV : V → Bool → Option V} {nbB : T × V → Bool → Option (T × V)} (h : Tiled nbV nbB) {c D : ℝ} (hD : 0 ≤ D) (hB : SB nbB c D) :
    SB nbV c (D + miss nbV) := by
  have unit : ∀ (ψ : Vec (V → Bool)) (y : ℝ), ‖ψ‖ = 1 → act (nG V) ψ = (y:ℂ) • ψ → gs (HN nbV) + c * (y - Fintype.card V / 2)^2 / Fintype.card V - (D + miss nbV) ≤ (ev ψ (HN nbV)).re := fun ψ y h1 hy => by
    set Φ := mb (Tb V T) (pvc fun _ : T => ψ) with hΦ
    have n0 : (1:ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos
    have v0 : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    have nΦ : ‖Φ‖ = 1 := by rw [← mv_norm (Tb V T), hΦ, mv_mb, pvc_n h1]
    have qΦ : act (nG (T × V)) Φ = ((Fintype.card T * y : ℝ):ℂ) • Φ := by
      have : mv (Tb V T) (act (nG (T × V)) Φ) = mv (Tb V T) (((Fintype.card T * y : ℝ):ℂ) • Φ) := by rw [nG_T, mv_act, mv_smul, hΦ, mv_mb, pvc_nG hy]
      have := congrArg (mb (Tb V T)) this
      have inv : ∀ w, mb (Tb V T) (mv (Tb V T) w) = w := fun w => by ext i; show w ((Tb V T).symm (Tb V T i)) = _; rw [Equiv.symm_apply_apply]
      rwa [inv, inv] at this
    have b := hB Φ _ qΦ
    rw [HB_eq h, gs_sub, mv_ev, hΦ, mv_mb, ← hΦ, nΦ, one_pow, mul_one, HB_pvc h h1 hy, show ((Fintype.card T : ℕ):ℂ) = ((Fintype.card T : ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at b
    have g : (Fintype.card T : ℝ) * (gs (HN nbV) - miss nbV) ≤ gs (HB nbV nbB) := by
      have hh : Herm (HB nbV nbB) := by
        have e : HB nbV nbB = (HN nbB).submatrix (Tb V T).symm (Tb V T).symm := by rw [HB_eq h]; ext a b; simp
        rw [e]; show (Matrix.submatrix _ _ _)ᴴ = _; rw [conjTranspose_submatrix, show (HN nbB)ᴴ = HN nbB from HN_h nbB]
      exact gs_ge_of hh fun w hw => by have := HB_ge (nbB := nbB) (nbV := nbV) w; rwa [hw, one_pow, mul_one] at this
    have cd : (Fintype.card (T × V) : ℝ) = Fintype.card T * Fintype.card V := by rw [Fintype.card_prod]; push_cast; rfl
    rw [cd] at b
    set n : ℝ := (Fintype.card T : ℝ); set M : ℝ := (Fintype.card V : ℝ)
    have q : c * (n * y - n * M / 2)^2 / (n * M) = n * (c * (y - M/2)^2 / M) := by field_simp
    rw [q] at b
    have np : 0 < n := by linarith
    have : n * (gs (HN nbV) + c * (y - M/2)^2 / M - (D + miss nbV)) ≤ n * (ev ψ (HN nbV)).re := by nlinarith
    exact le_of_mul_le_mul_left this np
  intro v y hv
  by_cases v0 : v = 0
  · subst v0; simp [ev, act]
  have p := norm_pos_iff.mpr v0
  have u := unit ((((‖v‖)⁻¹ : ℝ):ℂ) • v) y (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr p.le), inv_mul_cancel₀ p.ne']) (by rw [act_vsmul, hv, smul_comm])
  have e : (ev ((((‖v‖)⁻¹ : ℝ):ℂ) • v) (HN nbV)).re = (‖v‖^2)⁻¹ * (ev v (HN nbV)).re := by
    unfold ev; rw [act_vsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; congr 1; rw [← mul_inv, pow_two]
  rw [e, le_inv_mul_iff₀ (by positivity)] at u; linarith
end tile

/-! ## Shapes -/
/-- the graph of a square torus of side `L ≥ LX` -/
theorem SB_tor : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ LX : ℕ, ∀ L : ℕ, Even L → LX ≤ L → 2 ≤ L → SB (FHG.tor L).nb c C := by
  obtain ⟨c, c0, c1, C, hC, LX, H⟩ := torus_LB
  refine ⟨c, c0, c1, C, hC, LX, fun L ev' hL h2 => ?_⟩
  haveI : NeZero L := ⟨by omega⟩
  let nh : HI.Site L → Bool → Option (HI.Site L) := fun x j => some (x + e1 L (!j))
  have hH : HN nh = HX L := by
    unfold HN HX Exch; rw [neg_smul]; congr 2
    rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl (HI.Site L)) (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))]
    refine Finset.sum_congr rfl fun p _ => ?_
    show XX p.1 (p.1 + e1 L (!!p.2)) = _; rw [Bool.not_not]; rfl
  have s : SB nh c C := fun v y hv => by
    have := H L inferInstance ev' hL v y hv
    have cd : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
    rw [hH, cd]; exact this
  have e : (FHG.tor L).nb = pb (vE L).symm nh := by
    funext y j; obtain ⟨x, rfl⟩ := (vE L).surjective y
    show _ = Option.map _ (nh ((vE L).symm (vE L x)) j); rw [Equiv.symm_apply_apply]
    have := nb_vE h2 x (!j); rw [Bool.not_not] at this; exact this
  rw [e]; exact SB_pb _ s
/-- one direction of the tiling -/
def e1d {A a L : ℕ} (h : A * a = L) : Fin A × Fin a ≃ Fin L := finProdFinEquiv.trans (finCongr h)
lemma e1d_v {A a L : ℕ} (h : A * a = L) (t : Fin A) (v : Fin a) : (e1d h (t, v)).1 = v.1 + a * t.1 := rfl
def e2d {A a B b L : ℕ} (h : A * a = L) (h' : B * b = L) : (Fin A × Fin B) × (Fin a × Fin b) ≃ (FHG.tor L).V :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (e1d h) (e1d h'))
lemma e2d_1 {A a B b L : ℕ} (h : A * a = L) (h' : B * b = L) (t : Fin A × Fin B) (v : Fin a × Fin b) : (e2d h h' (t, v)).1.1 = v.1.1 + a * t.1.1 := rfl
lemma e2d_2 {A a B b L : ℕ} (h : A * a = L) (h' : B * b = L) (t : Fin A × Fin B) (v : Fin a × Fin b) : (e2d h h' (t, v)).2.1 = v.2.1 + b * t.2.1 := rfl
/-- the arithmetic of one direction -/
lemma ar1 {A a L t v : ℕ} (h : A * a = L) (ht : t < A) (hv : v + 1 < a) : v + a * t + 1 < L := by
  have := Nat.mul_le_mul_right a (show t + 1 ≤ A from ht); rw [h] at this; nlinarith
lemma ar2 {A a L t v v' : ℕ} (h : A * a = L) (hA : 2 ≤ A) (ht : t < A) (hv : v < a) (hn : ¬ v + 1 < a) (hv' : v' < a) :
    (v + a * t + 1 < L → v' + a * t ≠ v + a * t + 1) ∧ (¬ v + a * t + 1 < L → v' + a * t ≠ 0) := by
  refine ⟨fun _ => by omega, fun h1 h2 => ?_⟩
  have h3 := Nat.mul_le_mul_right a hA; rw [h] at h3
  have : a * t = 0 := by omega
  omega
theorem tiled_open {A a B b L : ℕ} (h : A * a = L) (h' : B * b = L) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    Tiled (T := Fin A × Fin B) (FHG.Shape.nb ⟨a, b, false⟩) (pb (e2d h h') (FHG.tor L).nb) := by
  constructor
  · intro t v j v' hv
    unfold pb; rw [Option.map_eq_some_iff]
    refine ⟨e2d h h' (t, v'), ?_, Equiv.symm_apply_apply _ _⟩
    unfold FHG.Shape.nb at hv ⊢
    cases j
    · rw [if_neg Bool.false_ne_true] at hv ⊢
      by_cases k : v.2.1 + 1 < b
      · rw [dif_pos k] at hv; obtain rfl := (Option.some.inj hv)
        rw [dif_pos (show (e2d h h' (t, v)).2.1 + 1 < (FHG.tor L).b from ar1 h' t.2.2 k)]; congr 1
        refine Prod.ext rfl (Fin.ext ?_); show v.2.1 + b * t.2.1 + 1 = v.2.1 + 1 + b * t.2.1; omega
      · rw [dif_neg k] at hv; exact absurd hv (by simp)
    · rw [if_pos rfl] at hv ⊢
      by_cases k : v.1.1 + 1 < a
      · rw [dif_pos k] at hv; obtain rfl := (Option.some.inj hv)
        rw [dif_pos (show (e2d h h' (t, v)).1.1 + 1 < (FHG.tor L).a from ar1 h t.1.2 k)]; congr 1
        refine Prod.ext (Fin.ext ?_) rfl; show v.1.1 + a * t.1.1 + 1 = v.1.1 + 1 + a * t.1.1; omega
      · rw [dif_neg k] at hv; exact absurd hv (by simp)
  · intro t v j hv t' v' h1 et; subst et
    unfold pb at h1; rw [Option.map_eq_some_iff] at h1
    obtain ⟨y, h1, h2⟩ := h1
    rw [Equiv.symm_apply_eq] at h2; subst h2
    unfold FHG.Shape.nb at hv h1
    cases j
    · rw [if_neg Bool.false_ne_true] at hv h1
      by_cases k : v.2.1 + 1 < b
      · rw [dif_pos k] at hv; exact absurd hv (by simp)
      · obtain ⟨q1, q2⟩ := ar2 h' hB t'.2.2 v.2.2 k v'.2.2
        by_cases m : (e2d h h' (t', v)).2.1 + 1 < (FHG.tor L).b
        · rw [dif_pos m] at h1; have := congrArg (fun z => z.2.1) (Option.some.inj h1); exact q1 m this.symm
        · rw [dif_neg m, if_pos (show (FHG.tor L).per = true from rfl)] at h1; have := congrArg (fun z => z.2.1) (Option.some.inj h1); exact q2 m this.symm
    · rw [if_pos rfl] at hv h1
      by_cases k : v.1.1 + 1 < a
      · rw [dif_pos k] at hv; exact absurd hv (by simp)
      · obtain ⟨q1, q2⟩ := ar2 h hA t'.1.2 v.1.2 k v'.1.2
        by_cases m : (e2d h h' (t', v)).1.1 + 1 < (FHG.tor L).a
        · rw [dif_pos m] at h1; have := congrArg (fun z => z.1.1) (Option.some.inj h1); exact q1 m this.symm
        · rw [dif_neg m, if_pos (show (FHG.tor L).per = true from rfl)] at h1; have := congrArg (fun z => z.1.1) (Option.some.inj h1); exact q2 m this.symm
/-- the number of missing edges of an open rectangle -/
lemma miss_open (a b : ℕ) : miss (FHG.Shape.nb ⟨a, b, false⟩) ≤ a + b := by
  unfold miss
  let f : (Fin a × Fin b) × Bool → Fin b ⊕ Fin a := fun p => if p.2 then Sum.inl p.1.2 else Sum.inr p.1.1
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun p : (Fin a × Fin b) × Bool => FHG.Shape.nb ⟨a, b, false⟩ p.1 p.2 = none) (t := Finset.univ) f (fun _ _ => Finset.mem_univ _) (by
    rintro ⟨⟨x, y⟩, j⟩ h1 ⟨⟨x', y'⟩, j'⟩ h2 h3
    rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
    have h1 := h1.2; have h2 := h2.2
    unfold FHG.Shape.nb at h1 h2
    cases j <;> cases j' <;> simp only [f, if_true, if_false, Bool.false_eq_true, reduceIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h3 h1 h2
    · have e1 : ¬ y.1 + 1 < b := fun h => by rw [dif_pos h] at h1; exact absurd h1 (by simp)
      have e2 : ¬ y'.1 + 1 < b := fun h => by rw [dif_pos h] at h2; exact absurd h2 (by simp)
      have : y = y' := Fin.ext (by have := y.2; have := y'.2; simp only [] at *; omega)
      rw [h3, this]
    · have e1 : ¬ x.1 + 1 < a := fun h => by rw [dif_pos h] at h1; exact absurd h1 (by simp)
      have e2 : ¬ x'.1 + 1 < a := fun h => by rw [dif_pos h] at h2; exact absurd h2 (by simp)
      have : x = x' := Fin.ext (by have := x.2; have := x'.2; simp only [] at *; omega)
      rw [h3, this])
  simpa [Finset.card_univ, Fintype.card_sum, add_comm] using this
/-- **(G5) in the sectors, for every shape** -/
theorem SB_all : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ LX : ℕ, (∀ L : ℕ, Even L → LX ≤ L → SB (FHG.tor L).nb c C) ∧
    ∀ s : FHG.Shape, 1 ≤ s.a → 1 ≤ s.b → SB s.nb c (C + 3 * (s.a + s.b)) := by
  obtain ⟨c, c0, c1, C, hC, LX, H⟩ := SB_tor
  refine ⟨c, c0, c1, C, hC, max LX 2, fun L e h => H L e ((le_max_left _ _).trans h) ((le_max_right _ _).trans h), fun s ha hb => ?_⟩
  obtain ⟨a, b, p⟩ := s
  simp only [] at ha hb
  have o : SB (FHG.Shape.nb ⟨a, b, false⟩) c (C + miss (FHG.Shape.nb ⟨a, b, false⟩)) := by
    set K := LX + 1 with hK
    have h : (2 * K * b) * a = 2 * K * (a * b) := by ring
    have h' : (2 * K * a) * b = 2 * K * (a * b) := by ring
    have ab : 1 ≤ a * b := Nat.mul_pos ha hb
    have Kb : 2 * K ≤ 2 * K * b := Nat.le_mul_of_pos_right _ hb
    have Ka : 2 * K ≤ 2 * K * a := Nat.le_mul_of_pos_right _ ha
    have Kab : 2 * K ≤ 2 * K * (a * b) := Nat.le_mul_of_pos_right _ ab
    haveI : Nonempty (Fin (2*K*b) × Fin (2*K*a)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    haveI : Nonempty (FHG.Shape.V ⟨a, b, false⟩) := ⟨(⟨0, ha⟩, ⟨0, hb⟩)⟩
    exact SB_tile (tiled_open h h' (by omega) (by omega)) hC.le (SB_pb _ (H _ (by rw [mul_assoc]; exact even_two_mul _) (by omega) (by omega)))
  have m := miss_open a b
  have m' : (miss (FHG.Shape.nb ⟨a, b, false⟩) : ℝ) ≤ a + b := by exact_mod_cast m
  have mono : ∀ {nb : Fin a × Fin b → Bool → Option (Fin a × Fin b)} {D D' : ℝ}, D ≤ D' → SB nb c D → SB nb c D' := fun hD h v y hv => by
    have := h v y hv; nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right hD (sq_nonneg ‖v‖)]
  cases p
  · refine mono ?_ o; show _ ≤ C + 3 * ((a:ℝ) + b); have : (0:ℝ) ≤ (a:ℝ) + b := by positivity
    linarith
  · have q := SB_edge (nb' := FHG.Shape.nb ⟨a, b, true⟩) o fun x j y h => by
      unfold FHG.Shape.nb at h ⊢
      cases j
      · rw [if_neg Bool.false_ne_true] at h ⊢
        by_cases k : x.2.1 + 1 < b
        · rw [dif_pos k] at h ⊢; exact h
        · rw [dif_neg k] at h; exact absurd h (by simp)
      · rw [if_pos rfl] at h ⊢
        by_cases k : x.1.1 + 1 < a
        · rw [dif_pos k] at h ⊢; exact h
        · rw [dif_neg k] at h; exact absurd h (by simp)
    refine mono ?_ q; show _ ≤ C + 3 * ((a:ℝ) + b); linarith
end FH.HX.Pm
#print axioms FH.HX.Pm.SB_all
