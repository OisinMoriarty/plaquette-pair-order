/-
FH.HX_A1m: two plaquettes: the inverse of `h_x + h_y` off the successful states, exact symmetric relations between the entries (A3), and their
error bound against an approximate solution (Lemma A.1, items 3 to 5).
-/
import FH.HX_A1k

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev
open scoped ComplexConjugate

section one
variable {D : Local} {σ : ℝ} (hO : One D σ)
include hO
/-- the local vectors -/
abbrev lvv (D : Local) (a : Bool) : Vec Loc := lv (vv D a)
lemma inner_o (a b : Bool) : (inner ℂ (lvv D a) (lvv D b) : ℂ) = if a = b then 1 else 0 := by
  have ov : ∑ t, vv D a t * vv D b t = if a = b then 1 else 0 := by
    cases a <;> cases b <;> simp only [vv, if_true, if_false, Bool.false_eq_true, reduceCtorEq]
    · exact nrm1 hO.unit2
    · exact hO.orth
    · rw [← hO.orth]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact nrm1 hO.unit4
  rw [PiLp.inner_apply]; show ∑ t, inner ℂ ((vv D a t : ℝ) : ℂ) ((vv D b t : ℝ) : ℂ) = _
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  rw [show (if a = b then (1:ℂ) else 0) = (((if a = b then (1:ℝ) else 0) : ℝ) : ℂ) by split_ifs <;> simp, ← ov]; push_cast
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _
omit hO in
lemma act_p (w : Vec Loc) : act (kb D.v2 D.v2 + kb D.v4 D.v4) w = (inner ℂ (lvv D false) w : ℂ) • lvv D false + (inner ℂ (lvv D true) w : ℂ) • lvv D true := by
  rw [act_add, act_kb, act_kb]; rfl
lemma nocc_o (a : Bool) (s : Loc) (h : vv D a s ≠ 0) : nocc s = if a then 4 else 2 := by
  cases a
  · have := hO.two s h; rw [nocc_ud, this.1, this.2]; rfl
  · have := hO.four s h; rw [nocc_ud, this.1, this.2]; rfl
lemma Ev_o (a : Bool) : Ev (lvv D a) := by
  unfold Ev Pi; ext s; rw [act_dg]
  by_cases h : vv D a s = 0
  · show _ * ((vv D a s : ℝ):ℂ) = ((vv D a s : ℝ):ℂ); rw [h]; simp
  · rw [nocc_o hO a s h]; cases a <;> (unfold sgn; norm_num)
lemma raw_o (a : Bool) : act (hRaw o1 ()) (up1 (lvv D a)) = ((if a then D.E4 else D.E2 : ℝ):ℂ) • up1 (lvv D a) := by
  cases a
  · exact hO.eig2
  · exact hO.eig4
lemma hl_o (a : Bool) : act (hl D) (lvv D a) = 0 := by
  have h1 : act (D.hx o1 ()) (up1 (lvv D a)) = 0 := by
    have e : D.hx o1 () = h0 - (D.E2:ℂ) • 1 - (D.muAt : ℂ) • (emb () (diagonal fun s => ((nocc s : ℂ) - 2))) := rfl
    have h5 : act (diagonal fun s : Loc => ((nocc s : ℂ) - 2)) (lvv D a) = ((if a then 2 else 0 : ℝ):ℂ) • lvv D a := by
      ext s; rw [act_dg, PiLp.smul_apply, smul_eq_mul]
      by_cases h : vv D a s = 0
      · show _ * ((vv D a s : ℝ):ℂ) = _ * ((vv D a s : ℝ):ℂ); rw [h]; simp
      · rw [nocc_o hO a s h]; cases a <;> norm_num
    have um : ∀ (c : ℂ) (w : Vec Loc), up1 (c • w) = c • up1 w := fun _ _ => rfl
    rw [e, act_sub, act_sub, act_smul, act_smul, act_one, raw_o hO, act_up1, h5, um, smul_smul, ← sub_smul, ← sub_smul]
    have : (((if a then D.E4 else D.E2 : ℝ):ℂ) - (D.E2:ℂ) - (D.muAt:ℂ) * ((if a then 2 else 0 : ℝ):ℂ)) = 0 := by
      unfold Local.muAt; cases a
      · simp
      · simp only [if_true]; push_cast; ring
    rw [this, zero_smul]
  rw [hx_emb, act_up1] at h1
  ext s; exact congrFun (congrArg (fun w : Vec U1 => (w : U1 → ℂ)) h1) fun _ => s
lemma gap_o (w : Vec Loc) : 0 ≤ (ev w (hl D - ((0.018:ℝ):ℂ) • qloc D)).re := by
  set u := act (qloc D) w with hu
  set p := act (kb D.v2 D.v2 + kb D.v4 D.v4) w with hp
  have wu : w = u + p := by rw [hu, hp]; unfold qloc; rw [act_sub, act_one, sub_add_cancel]
  have hp0 : act (hl D) p = 0 := by
    rw [hp, act_p, act_vadd, act_vsmul, act_vsmul, hl_o hO, hl_o hO]; simp
  have orth : ∀ a, (inner ℂ (lvv D a) u : ℂ) = 0 := fun a => by
    have : u = w - p := by rw [wu]; abel
    rw [this, inner_sub_right, hp, act_p, inner_add_right, inner_smul_right, inner_smul_right, inner_o hO, inner_o hO]
    cases a <;> simp
  have pu : (inner ℂ p u : ℂ) = 0 := by rw [hp, act_p, inner_add_left, inner_smul_left, inner_smul_left, orth, orth]; simp
  have e1 : ev w (hl D) = ev u (hl D) := by
    unfold ev; rw [wu, act_vadd, hp0, add_zero, inner_add_left]
    have : (inner ℂ p (act (hl D) u) : ℂ) = 0 := by rw [← inner_act, show (hl D)ᴴ = hl D from hl_herm, hp0, inner_zero_left]
    rw [this, add_zero]
  have e2 : (ev w (qloc D)).re = ‖u‖^2 := by
    unfold ev; rw [← hu]; nth_rewrite 1 [wu]; rw [inner_add_left, pu, add_zero, inner_self_eq_norm_sq_to_K]; norm_cast
  have g := hO.gap (up1 u) (by have := inner_up1 (lvv D false) u; rw [orth] at this; exact this) (by have := inner_up1 (lvv D true) u; rw [orth] at this; exact this)
  have e3 : ev (up1 u) (D.hx o1 ()) = ev u (hl D) := by unfold ev; rw [hx_emb, act_up1, inner_up1]
  have e4 : ‖up1 u‖^2 = ‖u‖^2 := by
    have := inner_up1 u u; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this; exact_mod_cast this
  rw [e3, e4] at g
  have : ev w (hl D - ((0.018:ℝ):ℂ) • qloc D) = ev w (hl D) - ((0.018:ℝ):ℂ) * ev w (qloc D) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
  rw [this, Complex.sub_re, Complex.re_ofReal_mul, e1, e2]; linarith
lemma pp_o : (kb D.v2 D.v2 + kb D.v4 D.v4) * (kb D.v2 D.v2 + kb D.v4 D.v4) = kb D.v2 D.v2 + kb D.v4 D.v4 := by
  refine mat_ext fun w => ?_
  rw [act_mul, act_p w, act_vadd, act_vsmul, act_vsmul, act_p, act_p, inner_o hO, inner_o hO, inner_o hO, inner_o hO]; simp
lemma hlp_o : hl D * (kb D.v2 D.v2 + kb D.v4 D.v4) = 0 := by
  refine mat_ext fun w => ?_
  rw [act_mul, act_p, act_vadd, act_vsmul, act_vsmul, hl_o hO, hl_o hO]
  have := act_smul (0:ℂ) (0 : Matrix Loc Loc ℂ) w; simp at this; simp [this]
/-- `h_x + h_y` -/
def A2p (D : Local) : Matrix Bq Bq ℂ := D.hx Local.o2 false + D.hx Local.o2 true
def Rp2 (D : Local) : Matrix Bq Bq ℂ := HI.fcal (A2p D) fun t => ((t⁻¹:ℝ):ℂ)
def P2 (D : Local) : Matrix Bq Bq ℂ := D.pS true * D.pS false
omit hO in
lemma A2p_herm : Herm (A2p D) := (hx_herm D _ _).add (hx_herm D _ _)
omit hO in
lemma ps_comm : D.pS true * D.pS false = (D.pS false * D.pS true : Matrix Bq Bq ℂ) := emb_comm (by simp) _ _
lemma ps_sq (x : Bool) : D.pS x * D.pS x = (D.pS x : Matrix Bq Bq ℂ) := by unfold Local.pS; rw [emb_mul, pp_o hO]
omit hO in
lemma P2_star : (P2 D)ᴴ = P2 D := by unfold P2; rw [conjTranspose_mul, pS_star, pS_star, ps_comm]
lemma hxp_o (x : Bool) : D.hx Local.o2 x * D.pS x = 0 := by
  rw [hx_emb]; unfold Local.pS; rw [emb_mul, hlp_o hO, ← zero_smul ℂ (1 : Matrix Loc Loc ℂ), emb_smul, zero_smul]
lemma A_P : A2p D * P2 D = 0 := by
  unfold A2p P2; rw [add_mul, ← mul_assoc (D.hx Local.o2 true), hxp_o hO, zero_mul, ps_comm, ← mul_assoc, hxp_o hO, zero_mul, add_zero]
lemma A_gap (v : Vec Bq) : 0.018 * ‖act (1 - P2 D) v‖^2 ≤ (ev v (A2p D)).re := by
  have hq : ∀ x : Bool, 0.018 * (ev v (D.qF x)).re ≤ (ev v (D.hx Local.o2 x)).re := fun x => by
    have h := emb_pos (hl_herm.sub ((show Herm (qloc D) from qloc_star).rsmul 0.018)) (gap_o hO) x v
    have qe : (D.qF x : Matrix Bq Bq ℂ) = emb x (qloc D) := by unfold Local.qF Local.pS qloc; rw [emb_sub', emb_one]
    rw [emb_sub', emb_smul, ← hx_emb (o := Local.o2), ← qe] at h
    have : ev v (D.hx Local.o2 x - ((0.018:ℝ):ℂ) • D.qF x) = ev v (D.hx Local.o2 x) - ((0.018:ℝ):ℂ) * ev v (D.qF x) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
    rw [this, Complex.sub_re, Complex.re_ofReal_mul] at h; linarith
  have qs : ∀ x, (D.qF x)ᴴ = (D.qF x : Matrix Bq Bq ℂ) := fun x => qF_star x
  have q2 : ∀ x, D.qF x * D.qF x = (D.qF x : Matrix Bq Bq ℂ) := fun x => by unfold Local.qF; rw [sub_mul, mul_sub, mul_sub, ps_sq hO]; simp
  have qc : D.qF true * D.qF false = (D.qF false * D.qF true : Matrix Bq Bq ℂ) := by unfold Local.qF; rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, ps_comm]; simp; abel
  have PP : (1 - P2 D)ᴴ * (1 - P2 D) = 1 - P2 D := by
    have : P2 D * P2 D = P2 D := by
      unfold P2; calc D.pS true * D.pS false * (D.pS true * D.pS false) = D.pS true * (D.pS false * D.pS true) * D.pS false := by simp only [mul_assoc]
        _ = (D.pS true * D.pS true) * (D.pS false * D.pS false) := by rw [← ps_comm]; simp only [mul_assoc]
        _ = _ := by rw [ps_sq hO, ps_sq hO]
    rw [conjTranspose_sub, conjTranspose_one, P2_star, sub_mul, mul_sub, mul_sub, this]; simp
  have e : (1 : Matrix Bq Bq ℂ) - P2 D + (D.qF true * D.qF false)ᴴ * (D.qF true * D.qF false) = D.qF false + D.qF true := by
    have : (D.qF true * D.qF false)ᴴ * (D.qF true * D.qF false) = (D.qF true * D.qF false : Matrix Bq Bq ℂ) := by
      rw [conjTranspose_mul, qs, qs, ← qc]
      calc D.qF true * D.qF false * (D.qF true * D.qF false) = D.qF true * (D.qF false * D.qF true) * D.qF false := by simp only [mul_assoc]
        _ = (D.qF true * D.qF true) * (D.qF false * D.qF false) := by rw [← qc]; simp only [mul_assoc]
        _ = _ := by rw [q2, q2]
    rw [this]; unfold P2 Local.qF; rw [sub_mul, mul_sub, mul_sub]; simp; abel
  have e' := congrArg (fun M => (ev v M).re) e
  simp only [ev_add', ev_self] at e'
  have e1 : (ev v (1 - P2 D)).re = ‖act (1 - P2 D) v‖^2 := by rw [← ev_self, PP]
  rw [e1] at e'
  unfold A2p; rw [ev_add']
  have := hq false; have := hq true; have := sq_nonneg ‖act (D.qF true * D.qF false) v‖
  linarith
lemma R_alg : A2p D * Rp2 D = 1 - P2 D ∧ Rp2 D * A2p D = 1 - P2 D ∧ Rp2 D * P2 D = 0 ∧ P2 D * Rp2 D = 0 :=
  inv_alg A2p_herm P2_star (A_P hO) (by norm_num) (A_gap hO)
/-- `‖R b‖ ≤ ‖b‖/0.018` -/
lemma R_le (b : Vec Bq) : ‖act (Rp2 D) b‖ ≤ ‖b‖ / 0.018 := by
  obtain ⟨h1, h2, h3, h4⟩ := R_alg hO
  set z := act (Rp2 D) b with hz
  have pz : act (P2 D) z = 0 := by rw [hz, ← act_mul, h4]; have := act_smul (0:ℂ) (0 : Matrix Bq Bq ℂ) b; simpa using this
  have g := A_gap hO z
  rw [act_sub, act_one, pz, sub_zero] at g
  have e : ev z (A2p D) = inner ℂ z b := by
    unfold ev; rw [hz, ← act_mul, h1, ← hz, act_sub, act_one, inner_sub_right, ← inner_act, P2_star, pz, inner_zero_left, sub_zero]
  rw [e] at g
  have c := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) z b)
  rw [le_div_iff₀ (by norm_num)]
  by_contra hc; push_neg at hc
  have zn := norm_nonneg z
  have : 0 < ‖z‖ := by by_contra h; have : ‖z‖ = 0 := le_antisymm (not_lt.mp h) zn; rw [this] at hc; have := norm_nonneg b; linarith
  nlinarith

/-- `W|ab⟩` -/
def bv (D : Local) (a b : Bool) : Vec Bq := act (Wop Local.o2 D.r false true) (tp (lvv D a) (lvv D b))
omit hO in
lemma pair_tp (a b : Bool) : D.pairV a b = tp (lvv D a) (lvv D b) := by
  ext s; show ((if a then D.v4 else D.v2) (s false) * (if b then D.v4 else D.v2) (s true) : ℂ) = ((vv D a (s false) : ℝ):ℂ) * ((vv D b (s true) : ℝ):ℂ); rfl
lemma P_bv (a b : Bool) : act (P2 D) (bv D a b) = 0 := by
  have k : act (D.pS false) (bv D a b) = 0 := by
    let K : Submodule ℂ (Vec Bq) := LinearMap.ker (toEuclideanLin (D.pS false : Matrix Bq Bq ℂ))
    have pz : ∀ u : Vec Loc, act Pi u = -u → act (kb D.v2 D.v2 + kb D.v4 D.v4) u = 0 := fun u hu => by
      have h : ∀ c, (inner ℂ (lvv D c) u : ℂ) = 0 := fun c => by
        have h1 : (inner ℂ (lvv D c) u : ℂ) = - inner ℂ (lvv D c) u := by
          nth_rewrite 1 [← show act Pi (lvv D c) = lvv D c from Ev_o hO c]; rw [inner_act_left, Pi_star, hu, inner_neg_right]
        linear_combination h1 / 2
      rw [act_p, h, h]; simp
    have z0 : ∀ v : Vec Loc, tp 0 v = 0 := fun v => by ext s; exact zero_mul _
    have mem : bv D a b ∈ K := by
      unfold bv; rw [W_tp (Ev_o hO a)]
      refine K.neg_mem (K.sum_mem fun i _ => K.sum_mem fun j _ => K.sum_mem fun s _ => K.smul_mem _ (K.sub_mem ?_ ?_))
      · show act (emb false _) _ = 0; rw [act_f, pz _ (od_cd (Ev_o hO a) _), z0]
      · show act (emb false _) _ = 0; rw [act_f, pz _ (od_c (Ev_o hO a) _), z0]
    exact mem
  unfold P2; rw [act_mul, k, act_zero]
omit hO in
lemma vEnt_R (a' b' a b : Bool) : D.vEnt a' b' a b = -(inner ℂ (bv D a' b') (act (Rp2 D) (bv D a b))) := by
  unfold Local.vEnt; rw [pair_tp, pair_tp, act_mul, act_mul]; unfold bv
  rw [inner_act_left, show (Wop Local.o2 D.r false true)ᴴ = Wop Local.o2 D.r false true from Wop_herm _ _ _ _]; rfl
/-- a solution of the linear equation gives the entry -/
lemma vEnt_of_sol {a' b' a b : Bool} {z : Vec Bq} (h : act (A2p D) z = bv D a b) : D.vEnt a' b' a b = -(inner ℂ (bv D a' b') z) := by
  obtain ⟨-, h2, -, -⟩ := R_alg hO
  rw [vEnt_R, ← h, ← act_mul, h2, act_sub, act_one, inner_sub_right, ← P2_star, ← inner_act_left, P_bv hO, inner_zero_left, sub_zero]
lemma A_bv (a b : Bool) : act (A2p D) (act (Rp2 D) (bv D a b)) = bv D a b := by
  rw [← act_mul, (R_alg hO).1, act_sub, act_one, P_bv hO, sub_zero]
lemma sw_bv (a b : Bool) : sw (bv D a b) = - bv D b a := W_sw (Ev_o hO a) (Ev_o hO b) _
/-- exchange symmetry -/
lemma vEnt_sw (a' b' a b : Bool) : D.vEnt a' b' a b = D.vEnt b' a' b a := by
  have e : act (A2p D) (sw (act (Rp2 D) (bv D a b))) = - bv D b a := by
    have g : ∀ z : Vec Bq, act (A2p D) (sw z) = sw (act (A2p D) z) := fun z => by
      unfold A2p; rw [act_add, act_add, map_add, hx_emb, hx_emb, act_sw, act_sw, add_comm]; rfl
    rw [g, A_bv hO, sw_bv hO]
  have e2 : act (A2p D) (-sw (act (Rp2 D) (bv D a b))) = bv D b a := by rw [← neg_one_smul ℂ, act_vsmul, e, neg_one_smul, neg_neg]
  rw [vEnt_of_sol hO e2, vEnt_R, inner_neg_right, ← neg_neg (bv D b' a'), ← sw_bv hO, inner_neg_left, inner_sw, neg_neg]
omit hO in
lemma R_herm2 : (Rp2 D)ᴴ = Rp2 D := by
  unfold Rp2; rw [fcal_star A2p_herm]; congr 1; funext t; simp
omit hO in
lemma vEnt_conj (a' b' a b : Bool) : conj (D.vEnt a' b' a b) = D.vEnt a b a' b' := by
  rw [vEnt_R, vEnt_R, map_neg, inner_conj_symm, inner_act_left, R_herm2]
end one
end FH.HX
#print axioms FH.HX.vEnt_sw
#print axioms FH.HX.R_le
#print axioms FH.HX.vEnt_of_sol
