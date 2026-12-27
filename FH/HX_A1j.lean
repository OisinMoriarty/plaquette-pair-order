/-
FH.HX_A1j: `one`: the one-plaquette fields of `Local.Good` for data built from `FH.A.Loc.OK`.
-/
import FH.HX_A1i

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
noncomputable section
namespace FH.HX
open FH.HI FH.HR A1
open T hiding ev

lemma opN_dg {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖d i‖ ≤ c) : opN (diagonal d) ≤ c := by
  refine opN_le hc fun v => ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [act_dg, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (sq_nonneg _)
/-- the one-plaquette part of `Local.Good`, with the distance to the certified vectors (`σ` is a common sign) -/
structure One (D : Local) (σ : ℝ) : Prop where
  sg : σ = 1 ∨ σ = -1
  unit2 : ‖lift1 D.v2‖ = 1
  unit4 : ‖lift1 D.v4‖ = 1
  orth : ∑ s, D.v2 s * D.v4 s = 0
  two : ∀ s, D.v2 s ≠ 0 → nup s = 1 ∧ ndn s = 1
  four : ∀ s, D.v4 s ≠ 0 → nup s = 2 ∧ ndn s = 2
  eig2 : act (hRaw o1 ()) (lift1 D.v2) = (D.E2 : ℂ) • lift1 D.v2
  eig4 : act (hRaw o1 ()) (lift1 D.v4) = (D.E4 : ℂ) • lift1 D.v4
  gap : ∀ v : EuclideanSpace ℂ (Unit → Loc), inner ℂ (lift1 D.v2) v = (0:ℂ) → inner ℂ (lift1 D.v4) v = (0:ℂ) →
    0.018 * ‖v‖^2 ≤ (ev v (D.hx o1 ())).re
  dval : ∃ ds : ℝ, inner ℂ (lift1 D.v2) (act (Dop o1 ()) (lift1 D.v4)) = (ds : ℂ) ∧ 2.71 < ds ∧ ds ≤ 8
  hE2 : |D.E2 - e2| ≤ 8 * dl
  hE4 : |D.E4 - e4| ≤ 8 * dl
  c2 : ‖lift1 D.v2 - (σ:ℂ) • vt V2‖ ≤ 800 * dl
  c4 : ‖lift1 D.v4 - (σ:ℂ) • vt V4‖ ≤ 800 * dl

/-- the local data, `τ'` a sign -/
def mkD (d : FH.A.Loc) (τ' r v0 f Js ds : ℝ) : Local where
  r := r
  E2 := d.E2
  E4 := d.E4
  v2 := fun s => d.φ false (cfg.symm fun _ => s)
  v4 := fun s => τ' * d.φ true (cfg.symm fun _ => s)
  dstar := ds
  v0 := v0
  f := f
  Js := Js
  τ := 1

lemma lift_v2 (d : FH.A.Loc) (τ' r v0 f Js ds : ℝ) : lift1 (mkD d τ' r v0 f Js ds).v2 = tw (d.v false) := rfl
lemma lift_v4 (d : FH.A.Loc) (τ' r v0 f Js ds : ℝ) : lift1 (mkD d τ' r v0 f Js ds).v4 = (τ':ℂ) • tw (d.v true) := by
  ext s; show (((τ' * _ : ℝ)):ℂ) = _ * _; push_cast; rfl
lemma RV_tw (d : FH.A.Loc) (a : Bool) : RV (tw (d.v a)) := fun s => Complex.conj_ofReal _
lemma lift_nz {v : Loc → ℝ} {s : Loc} (h : v s ≠ 0) : lift1 v (fun _ => s) ≠ 0 := by show ((v s : ℝ):ℂ) ≠ 0; exact_mod_cast h
lemma tw_n (d : FH.A.Loc) (h : d.OK) (a : Bool) : ‖tw (d.v a)‖ = 1 := by
  have : ‖tw (d.v a)‖^2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← h.unit a]
    refine (Finset.sum_congr rfl fun s _ => ?_).trans (Equiv.sum_comp cfg.symm fun S => d.φ a S ^ 2)
    show ‖((d.φ a (cfg.symm s) : ℝ):ℂ)‖^2 = _; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
lemma nd_bd (w : Vec U1) : |(ev w nd).re - 2 * ‖w‖^2| ≤ 6 * ‖w‖^2 := by
  have e : (ev w nd).re - 2 * ‖w‖^2 = (ev w (diagonal fun s : U1 => ((nocc (s ()) : ℂ) - 2))).re := by
    have : (diagonal fun s : U1 => ((nocc (s ()) : ℂ) - 2)) = nd + ((-2:ℤ):ℂ) • 1 := by
      ext s t; unfold nd; by_cases h : s = t
      · subst h; simp [sub_eq_add_neg]
      · simp [h]
    rw [this, ev_add', ev_sm', ev_one']; push_cast; ring
  have b : opN (diagonal fun s : U1 => ((nocc (s ()) : ℂ) - 2)) ≤ 6 := opN_dg _ (by norm_num) fun s => by
    have h : nocc (s ()) ≤ 8 := by unfold nocc; exact (Finset.card_filter_le _ _).trans (by decide)
    have : ((nocc (s ()) : ℂ) - 2) = (((nocc (s ()) : ℝ) - 2 : ℝ):ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have : (nocc (s ()) : ℝ) ≤ 8 := by exact_mod_cast h
    have : (0:ℝ) ≤ nocc (s ()) := by positivity
    constructor <;> linarith
  rw [e]; unfold ev
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := act_le (diagonal fun s : U1 => ((nocc (s ()) : ℂ) - 2)) w
  have h2 := mul_le_mul_of_nonneg_right b (norm_nonneg w)
  calc _ ≤ ‖w‖ * (6 * ‖w‖) := mul_le_mul_of_nonneg_left (this.trans h2) (norm_nonneg w)
    _ = _ := by ring
lemma hx_o1 (D : Local) (w : Vec U1) : (ev w (D.hx o1 ())).re = (ev w h0).re - D.E2 * ‖w‖^2 - D.muAt * ((ev w nd).re - 2 * ‖w‖^2) := by
  have e : D.hx o1 () = h0 - (D.E2:ℂ) • 1 - (D.muAt : ℂ) • (nd - (2:ℂ) • 1) := by
    unfold Local.hx; congr 2; ext s t; rw [emb_unit]
    unfold nd; by_cases h : s = t
    · subst h; simp
    · have : s () ≠ t () := fun a => h (by funext x; exact a)
      simp [h, this]
  have o : (inner ℂ w w : ℂ) = ((‖w‖^2 : ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [e]; unfold ev; rw [act_sub, act_sub, act_smul, act_smul, act_sub, act_smul, act_one, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, o]
  rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.ofReal_re]
lemma e2_bd : |e2| ≤ 4 ∧ |e4| ≤ 4 := by
  have a : |(eN2:ℝ)| ≤ 4 * Sr := by have : |eN2| ≤ 4 * SS := by decide +kernel
                                    have h : ((|eN2| : ℤ):ℝ) ≤ ((4 * SS : ℤ):ℝ) := by exact_mod_cast this
                                    push_cast [SS_r] at h; exact h
  have b : |(eN4:ℝ)| ≤ 4 * Sr := by have : |eN4| ≤ 4 * SS := by decide +kernel
                                    have h : ((|eN4| : ℤ):ℝ) ≤ ((4 * SS : ℤ):ℝ) := by exact_mod_cast this
                                    push_cast [SS_r] at h; exact h
  unfold e2 e4; rw [abs_div, abs_div, abs_of_pos Sr_pos, div_le_iff₀ Sr_pos, div_le_iff₀ Sr_pos]; exact ⟨a, b⟩
lemma vt_le {V : T} (h : |‖vt V‖^2 - 1| ≤ dl) : ‖vt V‖ ≤ 1.1 := by
  have := (abs_le.mp h).2; have := dl_le
  by_contra hc; push_neg at hc; nlinarith
/-- a vector orthogonal to the exact vector is nearly orthogonal to the approximate one -/
lemma ov_small {x v w : Vec U1} {σ : ℝ} (sg : σ = 1 ∨ σ = -1) (c : ‖v - (σ:ℂ) • x‖ ≤ 800 * dl) (o : (inner ℂ v w : ℂ) = 0) : ‖(inner ℂ x w : ℂ)‖^2 ≤ dl * ‖w‖^2 := by
  have h1 : (inner ℂ (v - (σ:ℂ) • x) w : ℂ) = -(σ:ℂ) * inner ℂ x w := by rw [inner_sub_left, o, inner_smul_left, Complex.conj_ofReal]; ring
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (v - (σ:ℂ) • x) w
  have h3 : ‖-(σ:ℂ)‖ = 1 := by rcases sg with rfl | rfl <;> simp
  rw [h1, norm_mul, h3, one_mul] at h2
  have h4 : ‖(inner ℂ x w : ℂ)‖ ≤ 800 * dl * ‖w‖ := h2.trans (mul_le_mul_of_nonneg_right c (norm_nonneg w))
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have h6 : (800 * dl)^2 ≤ dl := by have := mul_le_mul_of_nonneg_left dl_le dl_pos.le; nlinarith
  calc _ ≤ (800 * dl)^2 * ‖w‖^2 := by rw [← mul_pow]; exact h5
    _ ≤ _ := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)

theorem one (d : FH.A.Loc) (h : d.OK) : ∃ τ' σ : ℝ, (τ' = 1 ∨ τ' = -1) ∧ ∀ r v0 f Js ds, One (mkD d τ' r v0 f Js ds) σ := by
  obtain ⟨s2, q2⟩ := (eig_tw 2 d.E2 _).mp h.mem2
  obtain ⟨s4, q4⟩ := (eig_tw 4 d.E4 _).mp h.mem4
  have n2 := vt_n wfV2 ckN2; have n4 := vt_n wfV4 ckN4
  have d1 : dl ≤ 1e-9 := dl_le.trans (by norm_num)
  obtain ⟨a2, σ, sg, c2⟩ := near (U := SN 2) (hRaw_herm o1 ()) pos2 s2 (fun c => (SNs 2).sub_mem s2 ((SNs 2).smul_mem c SN2)) (vt_r ckR2) n2 (tw_n d h false) q2
    (minp h.low2 _ SN2) ((RV_vt V2).im (RV_tw d false)) dl_pos d1
  obtain ⟨a4, σ4, sg4, c4⟩ := near (U := SN 4) (hRaw_herm o1 ()) pos4 s4 (fun c => (SNs 4).sub_mem s4 ((SNs 4).smul_mem c SN4)) (vt_r ckR4) n4 (tw_n d h true) q4
    (minp h.low4 _ SN4) ((RV_vt V4).im (RV_tw d true)) dl_pos d1
  have tsg : σ * σ4 = 1 ∨ σ * σ4 = -1 := by rcases sg with rfl | rfl <;> rcases sg4 with rfl | rfl <;> norm_num
  refine ⟨σ * σ4, σ, tsg, fun r v0 f Js ds => ?_⟩
  have t1 : ‖((σ * σ4 : ℝ):ℂ)‖ = 1 := by rw [Complex.norm_real]; rcases tsg with h | h <;> rw [h] <;> simp
  have c4' : ‖((σ * σ4 : ℝ):ℂ) • tw (d.v true) - (σ:ℂ) • vt V4‖ ≤ 800 * dl := by
    have : ((σ * σ4 : ℝ):ℂ) • tw (d.v true) - (σ:ℂ) • vt V4 = ((σ * σ4 : ℝ):ℂ) • (tw (d.v true) - (σ4:ℂ) • vt V4) := by
      have h2 : ((σ * σ4 : ℝ):ℂ) * (σ4:ℂ) = (σ:ℂ) := by rw [← Complex.ofReal_mul]; congr 1; rcases sg4 with rfl | rfl <;> ring
      rw [smul_sub, smul_smul, h2]
    rw [this, norm_smul, t1, one_mul]; exact c4
  have u4 : ‖((σ * σ4 : ℝ):ℂ) • tw (d.v true)‖ = 1 := by rw [norm_smul, t1, one_mul, tw_n d h]
  have g4 : act h0 (((σ * σ4 : ℝ):ℂ) • tw (d.v true)) = (d.E4:ℂ) • (((σ * σ4 : ℝ):ℂ) • tw (d.v true)) := by rw [act_vsmul, q4, smul_comm]
  have s4' : SN 4 (((σ * σ4 : ℝ):ℂ) • tw (d.v true)) := (SNs 4).smul_mem _ s4
  have rv4 : RV (((σ * σ4 : ℝ):ℂ) • tw (d.v true)) := RV.smul _ (RV_tw d true)
  rw [← lift_v4 d (σ * σ4) r v0 f Js ds] at c4' u4 g4 s4' rv4
  set D := mkD d (σ * σ4) r v0 f Js ds with hD
  have c2' : ‖lift1 D.v2 - (σ:ℂ) • vt V2‖ ≤ 800 * dl := c2
  have ov : (inner ℂ (lift1 D.v2) (lift1 D.v4) : ℂ) = 0 := disj fun s hs => by by_contra h1; have := s4' s h1; rw [s2 s hs] at this; omega
  have tw' : ∀ s, D.v2 s ≠ 0 → nup s = 1 ∧ ndn s = 1 := fun s hs => by
    have h1 := sup_near pos2 (fun t ht => (vt_sup ckV2 t ht).1) s2 q2 a2 (fun _ => s) (lift_nz hs)
    have h2 : nocc s = 2 := s2 (fun _ => s) (lift_nz hs)
    rw [nocc_ud] at h2; exact ⟨h1, by simp only at h1; omega⟩
  have fo' : ∀ s, D.v4 s ≠ 0 → nup s = 2 ∧ ndn s = 2 := fun s hs => by
    have h1 := sup_near pos4 (fun t ht => (vt_sup ckV4 t ht).1) s4' g4 a4 (fun _ => s) (lift_nz hs)
    have h2 : nocc s = 4 := s4' (fun _ => s) (lift_nz hs)
    rw [nocc_ud] at h2; exact ⟨h1, by simp only at h1; omega⟩
  refine ⟨sg, tw_n d h false, u4, ?_, tw', fo', q2, g4, ?_, ?_, a2, a4, c2', c4'⟩
  · have : ((∑ s, D.v2 s * D.v4 s : ℝ):ℂ) = 0 := by
      rw [← ov, PiLp.inner_apply, ← (Equiv.funUnique Unit Loc).sum_comp]; push_cast
      exact Finset.sum_congr rfl fun s _ => by rw [RCLike.inner_apply]; show _ = ((D.v4 (s ()) : ℝ):ℂ) * (starRingEnd ℂ) ((D.v2 (s ()) : ℝ):ℂ); rw [Complex.conj_ofReal, mul_comm]; rfl
    exact_mod_cast this
  · intro w o2 o4
    have p := posP w
    have w2 := ov_small sg c2' o2; have w4 := ov_small sg c4' o4
    have nb := nd_bd w
    rw [hx_o1]
    have E2 : |D.E2 - e2| ≤ 8 * dl := a2
    have E4 : |D.E4 - e4| ≤ 8 * dl := a4
    have wn := sq_nonneg ‖w‖
    have dd := dl_le
    unfold Local.muAt
    generalize (ev w nd).re - 2 * ‖w‖^2 = X at *
    generalize ‖w‖^2 = W at *
    have k1 : |((D.E4 - D.E2) / 2 - (e4 - e2) / 2) * X| ≤ 8 * dl * (6 * W) := by
      rw [abs_mul]; refine mul_le_mul ?_ nb (abs_nonneg _) (by have := dl_pos; linarith)
      obtain ⟨x1, x2⟩ := abs_le.mp E2; obtain ⟨y1, y2⟩ := abs_le.mp E4
      rw [abs_le]; constructor <;> linarith
    have k2 : (D.E2 - e2) * W ≤ 8 * dl * W := mul_le_mul_of_nonneg_right (abs_le.mp E2).2 wn
    have k3 := (abs_le.mp k1).2
    have k4 := mul_le_mul_of_nonneg_right dd wn
    linarith
  · have im := ((RV_tw d false : RV (lift1 D.v2))).im (RV.act Dop_RM rv4)
    refine ⟨(inner ℂ (lift1 D.v2) (act (Dop o1 ()) (lift1 D.v4)) : ℂ).re, Complex.ext rfl (by simpa using im), ?_, ?_⟩
    · have k : (inner ℂ (lift1 D.v2) (act (Dop o1 ()) (lift1 D.v4)) : ℂ) = inner ℂ (vt V2) (act (Dop o1 ()) (vt V4)) + (inner ℂ (lift1 D.v2 - (σ:ℂ) • vt V2) (act (Dop o1 ()) (lift1 D.v4)) +
          inner ℂ ((σ:ℂ) • vt V2) (act (Dop o1 ()) (lift1 D.v4 - (σ:ℂ) • vt V4))) := by
        have s : (starRingEnd ℂ) (σ:ℂ) * (σ:ℂ) = 1 := by rw [Complex.conj_ofReal, ← Complex.ofReal_mul]; rcases sg with rfl | rfl <;> norm_num
        have a : act (Dop o1 ()) (lift1 D.v4 - (σ:ℂ) • vt V4) = act (Dop o1 ()) (lift1 D.v4) - (σ:ℂ) • act (Dop o1 ()) (vt V4) := by rw [sub_eq_add_neg, ← neg_smul, act_vadd, act_vsmul, neg_smul, ← sub_eq_add_neg]
        rw [a, inner_sub_left, inner_sub_right, inner_smul_left (vt V2) ((σ:ℂ) • act (Dop o1 ()) (vt V4)), inner_smul_right, ← mul_assoc, s, one_mul]; ring
      have e1 : (inner ℂ (vt V2) (act (Dop o1 ()) (vt V4)) : ℂ) = ((Sr⁻¹^2 * (ip V2 (OE.Dp.run V4) : ℤ) : ℝ):ℂ) := by
        rw [← den_Dp, act_vt _ ok_Dp]; unfold vt; rw [inner_smul_left, inner_smul_right, inner1 _ _ wfV2 ckD.2, Complex.conj_ofReal]; push_cast; ring
      have e2 : 2.72 ≤ Sr⁻¹^2 * ((ip V2 (OE.Dp.run V4) : ℤ):ℝ) := by
        have h1 : ((272 * (SS*SS) : ℤ):ℝ) ≤ ((100 * ip V2 (OE.Dp.run V4) : ℤ):ℝ) := by exact_mod_cast ckD.1
        push_cast [SS_r] at h1
        have S0 := Sr_pos
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
      have n1 : ‖act (Dop o1 ()) (lift1 D.v4)‖ ≤ 8 := (act_le _ _).trans (by rw [u4, mul_one]; exact Dop_8)
      have n2' : ‖act (Dop o1 ()) (lift1 D.v4 - (σ:ℂ) • vt V4)‖ ≤ 8 * (800 * dl) := (act_le _ _).trans (mul_le_mul Dop_8 c4' (norm_nonneg _) (by norm_num))
      have n3 : ‖(σ:ℂ) • vt V2‖ ≤ 1.1 := by rw [norm_smul, Complex.norm_real, show ‖σ‖ = 1 by rcases sg with rfl | rfl <;> simp, one_mul]; exact vt_le n2
      have b1 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (lift1 D.v2 - (σ:ℂ) • vt V2) (act (Dop o1 ()) (lift1 D.v4))).trans (mul_le_mul c2' n1 (norm_nonneg _) (by have := dl_pos; positivity)))
      have b2 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) ((σ:ℂ) • vt V2) (act (Dop o1 ()) (lift1 D.v4 - (σ:ℂ) • vt V4))).trans (mul_le_mul n3 n2' (norm_nonneg _) (by norm_num)))
      rw [k, e1, Complex.add_re, Complex.add_re, Complex.ofReal_re]
      have := (abs_le.mp b1).1; have := (abs_le.mp b2).1; have := dl_le
      linarith
    · refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [show ‖lift1 D.v2‖ = 1 from tw_n d h false, one_mul]
      exact (act_le _ _).trans (by rw [u4, mul_one]; exact Dop_8)
end FH.HX
#print axioms FH.HX.one
