/-
FH.HX_UG: the eigenvector step of Lemma G.12 for `modelP D pref`: `Eig12s` (= `FHGR.Eig12` with the subgradient hypothesis of Theorem G.5 added) and Lemma G.12 from it.
Without `Sub` the statement would need `log 0 = 0 ≤ P_d(0,v)` for arbitrary `m` when the true trace vanishes.
-/
import FH.HX_UF
import FH.GR_13

open Matrix Filter Topology FH FHG
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

/-- `Eig12` in the setting of Theorem G.5: `m` is the fixed subgradient -/
def Eig12s (M : Model) : Prop := ∃ c1 > 0, ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), 4 ≤ d → d0 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m →
  ∀ (y : Fld) (g : ℝ), 0 ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → |y.v| ≤ Cy * (d : ℝ) ^ (-F.γ) →
    Pd M q μ m d J y g ≤ Pd M q μ m d J { v := y.v } 0 + C * (y.b1 ^ 2 + y.b2 ^ 2 + y.s ^ 2 + g) + C / d

section
variable {D : Local}
lemma KP_Hmu (D : Local) (ε μ v : ℝ) (n : ℕ) (h4 : 4 ≤ n+1) : -FH.P.KP D ε μ (FHG.tor (n+1)) { v := v } 0 = Hmu D (n+1) ε (μ + v / D.τ) := by
  have e : FH.P.HP D ε (FHG.tor (n + 1)) { v := v } = Hhat D (n + 1) ε := by rw [← HP_tor D ε n (by omega)]; unfold FH.P.HP; congr 1
  unfold FH.P.KP Hmu; rw [e, Complex.ofReal_zero, zero_smul, add_zero, ← QS_tor, neg_add, neg_neg]; exact (sub_eq_add_neg _ _).symm
lemma cT (d : ℕ) : (Fintype.card (FHG.tor d).V : ℝ) = (d:ℝ)^2 := by rw [show Fintype.card (FHG.tor d).V = d * d by simp [FHG.tor]]; push_cast; ring
include D in
lemma Cxy_le (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] (x y : S) : opN (Cxy D x y) ≤ 2 := by
  have b : ∀ x : S, opN (D.bF x : Matrix (S → Loc) (S → Loc) ℂ) ≤ 1 := fun x => bF_opN hD x
  have l : ∀ x, opN (FH.HI.l1 (D.bF x : Matrix (S → Loc) (S → Loc) ℂ)) ≤ 1 := fun x => (opN_kl _).trans (b x)
  have r : ∀ x, opN (FH.HI.l2 (D.bF x : Matrix (S → Loc) (S → Loc) ℂ)) ≤ 1 := fun x => (opN_kr _).trans (b x)
  have m : ∀ {A B : Matrix ((S → Loc) × (S → Loc)) ((S → Loc) × (S → Loc)) ℂ}, opN A ≤ 1 → opN B ≤ 1 → opN (Aᴴ * B) ≤ 1 := fun ha hb =>
    (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans ha) (opN_nonneg _) hb)
  unfold Cxy; refine (opN_add _ _).trans ?_; linarith [m (l x) (r y), m (r x) (l y)]
/-- the skew term -/
lemma Sk_form (hD : D.Good) {d : ℕ} (hs : (FHG.tor d).Ok) (y : Fld) {β : ℝ} (hβ : β ≤ 1) (h1 : |y.b1| ≤ β) (h2 : |y.b2| ≤ β) :
    Le ((y.s:ℂ) • SkP D (FHG.tor d) y) (16 * (y.s^2 + β^2) * (d:ℝ)^2) := fun v => by
  have hb : |bax y| ≤ β := by unfold bax; split_ifs <;> assumption
  have b0 : 0 ≤ β := (abs_nonneg _).trans hb
  have one : ∀ e : Bd (FHG.tor d), |(ev v (if e.1.2 = y.hor then (Real.exp (bax y) : ℂ) • Cxy D (bsn e) (bfs e) - (Real.exp (-bax y) : ℂ) • (Cxy D (bsn e) (bfs e))ᴴ else 0)).re| ≤ 8 * β * ‖v‖^2 := fun e => by
    split_ifs
    · rw [ev_sub', ev_smul, ev_smul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ev_st, ← sub_mul, abs_mul]
      have a := (co_exp hb hβ); have a' := co_exp (t := -bax y) (by rwa [abs_neg]) hβ
      have k1 := Real.abs_exp_sub_one_le (hb.trans hβ); have k2 := Real.abs_exp_sub_one_le (x := -bax y) (by rw [abs_neg]; exact hb.trans hβ)
      rw [abs_neg] at k2
      have k : |Real.exp (bax y) - Real.exp (-bax y)| ≤ 4 * β := by
        have k1' := abs_le.mp k1; have k2' := abs_le.mp k2; rw [abs_le]; constructor <;> linarith [k1'.1, k1'.2, k2'.1, k2'.2]
      have c := (re_ev_le v (Cxy D (bsn e) (bfs e))).trans (mul_le_mul_of_nonneg_right (Cxy_le hD _ _) (sq_nonneg _))
      calc _ ≤ (4 * β) * (2 * ‖v‖^2) := mul_le_mul k c (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [show ev v (0 : Matrix _ _ ℂ) = 0 by unfold ev; rw [show act (0 : Matrix _ _ ℂ) v = 0 by ext i; rw [act_apply]; simp, inner_zero_right]]; simp; positivity
  have tot : |(ev v (SkP D (FHG.tor d) y)).re| ≤ (4 * (d:ℝ)^2) * (8 * β * ‖v‖^2) := by
    unfold SkP; rw [ev_sum, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun e _ => one e).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]; have := card_I (gr_ok hs); rw [cT] at this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  rw [ev_smul, Complex.re_ofReal_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have q : |y.s| * β ≤ (y.s^2 + β^2)/2 := by nlinarith [sq_nonneg (|y.s| - β), sq_abs y.s]
  calc _ ≤ |y.s| * ((4 * (d:ℝ)^2) * (8 * β * ‖v‖^2)) := mul_le_mul_of_nonneg_left tot (abs_nonneg _)
    _ = 32 * (d:ℝ)^2 * ‖v‖^2 * (|y.s| * β) := by ring
    _ ≤ 32 * (d:ℝ)^2 * ‖v‖^2 * ((y.s^2 + β^2)/2) := mul_le_mul_of_nonneg_left q (by positivity)
    _ = _ := by ring
/-- the trace bound -/
lemma Zex_le {ε μ ν : ℝ} {n J : ℕ} {y : Fld} {g c c' : ℝ} (τ0 : 0 < D.τ) (h : Le (FH.P.KP D ε μ (FHG.tor (n+1)) y g) c) (h' : Le ((y.s:ℂ) • SkP D (FHG.tor (n+1)) y) c') :
    |ZexP D ε μ ν (n+1) J y g| ≤ Real.exp (-(y.v * ν * tvol (n+1) J)) * (Real.exp (2 * ((n+1:ℕ):ℝ)^2 * lgL) * Real.exp (D.τ * J * (c + c + c'))) := by
  unfold ZexP; rw [abs_mul, abs_of_pos (Real.exp_pos _)]; refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (tr_le _).trans (mul_le_mul (le_of_eq ?_) (opN_E ((h.two.ad h').sm (by positivity))) (opN_nonneg _) (Real.exp_pos _).le)
  rw [Fintype.card_prod, Fintype.card_fun]; push_cast
  have lp : (0:ℝ) < Fintype.card Loc := by exact_mod_cast Fintype.card_pos (α := Loc)
  have : ((Fintype.card Loc : ℝ)) ^ Fintype.card (FHG.tor (n+1)).V = Real.exp (((n+1:ℕ):ℝ)^2 * lgL) := by
    unfold lgL; rw [← cT, mul_comm, Real.exp_mul, Real.exp_log lp, Real.rpow_natCast]
  rw [this, ← Real.exp_add]; congr 1; push_cast; ring
/-- one layer without tilts and pins -/
lemma z1_low (hD : D.Good) (ε μ v : ℝ) (n : ℕ) (h4 : 4 ≤ n+1) {t : ℝ} (ht : 0 < t) :
    -(t * gs (Hmu D (n+1) ε (μ + v / D.τ))) ≤ Real.log (z1 D ε μ (FHG.tor (n+1)) { v := v } 0 t) := by
  have := (pf_bd (KP_herm D ε μ (FHG.tor (n+1)) v 0 0 false) ht).1
  rw [← z1_pf] at this
  rwa [show -FH.P.KP D ε μ (FHG.tor (n+1)) ⟨0, 0, v, 0, false⟩ 0 = Hmu D (n+1) ε (μ + v / D.τ) from KP_Hmu D ε μ v n h4] at this
variable (pref : FHG.Fix3 → FHG.Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → FHG.MPot)
/-- `P_d(0,v)` through the one-layer pressure -/
lemma Pd_v (hD : D.Good) {q : Par} {μ m v : ℝ} {n J : ℕ} (hJ : 0 < J) :
    Pd (modelP D pref) q μ m (n+1) J { v := v } 0 = -(2 * m * v) + 2 * D.τ * ((modelP D pref).lay q.ε (tor (n+1))).pr (D.τ * J) (μ + v / D.τ) 0 0 ∧
    Pd (modelP D pref) q μ m (n+1) J { v := v } 0 * tvol (n+1) J = -(v * (2*m) * tvol (n+1) J) + 2 * Real.log (z1 D q.ε μ (FHG.tor (n+1)) { v := v } 0 (D.τ * J)) := by
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have V0 : 0 < tvol (n+1) J := by unfold tvol; positivity
  have τ0 := hD.τpos
  have l := log_ZexP D q.ε μ (2*m) (n+1) J { v := v } 0 rfl (z1_pos D q.ε μ (FHG.tor (n+1)) v 0 0 (D.τ * J) false).ne'
  have a : Pd (modelP D pref) q μ m (n+1) J { v := v } 0 = Real.log (ZexP D q.ε μ (2*m) (n+1) J { v := v } 0) / tvol (n+1) J := rfl
  constructor
  · rw [a, l]
    have : ((modelP D pref).lay q.ε (tor (n+1))).pr (D.τ * J) (μ + v / D.τ) 0 0 = Real.log (z1 D q.ε μ (FHG.tor (n+1)) { v := v } 0 (D.τ * J)) / (D.τ * J * ((n+1:ℕ):ℝ)^2) := by
      show Real.log (FHG.trE (D.τ * J) ((layP D q.ε (FHG.tor (n+1))).K (μ + v / D.τ) 0 0)) / (D.τ * J * (((n+1:ℕ):ℝ) * ((n+1:ℕ):ℝ))) = _
      rw [← layP_trE, pow_two]
    rw [this]; unfold tvol; field_simp
  · rw [a, l, div_mul_cancel₀ _ V0.ne']
set_option maxHeartbeats 2000000 in
/-- **the eigenvector step of Lemma G.12** -/
theorem Eig12s_proof (hD : D.Good) : Eig12s (modelP D pref) := by
  obtain ⟨C1, e1, hC1, he1, hK⟩ := KP_form hD
  obtain ⟨C3, e3, hC3, he3, -, h3⟩ := H_3_proof hD
  obtain ⟨eG, heG, CG, hCG, hG⟩ := G_1_modelP hD pref
  have τ0 := hD.τpos
  have l0 := lgL_nn
  refine ⟨1, one_pos, 2 * lgL + D.τ * (2 * C1 + 16) + 4 * CG * (D.τ + 1) + 1, by positivity, fun F hF _ => ?_⟩
  refine ⟨⟨1, fun _ _ _ _ => 1, min (min e1 (min e3 eG)) (1 / (4 * (C3 + 1))), by positivity⟩, fun Cy hCy => ?_⟩
  have ev : ∀ᶠ d : ℝ in atTop, d ^ (-F.γ) < D.τ / (2 * Cy) := (tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (by positivity))
  obtain ⟨d2, h2'⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop (1 / D.τ)))
  refine ⟨⌈d2⌉₊, fun q hq μ m d J h4 hd hT hI hS y g hg g1 hb hs hv => ?_⟩
  obtain ⟨a1, a2⟩ := h2' d ((Nat.le_ceil d2).trans (by exact_mod_cast hd))
  obtain ⟨n, rfl⟩ : ∃ n, d = n+1 := ⟨d-1, by omega⟩
  set dr : ℝ := ((n+1:ℕ):ℝ) with hdr
  have d1 : (4:ℝ) ≤ dr := by rw [hdr]; exact_mod_cast h4
  have dp : 0 < dr := by linarith
  have hJd : n+1 ≤ J := hT.2.2.1
  have J0 : 0 < J := by omega
  have Jd : dr ≤ J := by rw [hdr]; exact_mod_cast hJd
  have Jp : (0:ℝ) < J := by linarith
  have hε := hq.e.1
  have εm : q.ε ≤ min (min e1 (min e3 eG)) (1 / (4 * (C3 + 1))) := hq.e.2.2.2
  have ε1 : q.ε ≤ e1 := εm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ε3 : q.ε ≤ e3 := εm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have εG : q.ε ≤ eG := εm.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ε4 : C3 * q.ε ≤ 1/4 := by
    have := εm.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; nlinarith
  -- the slopes
  have mu : |μ| ≤ 1/4 := by
    have hI' : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * dr ^ (-F.δμ) := hI
    have p : dr ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by have := hF.gpos; unfold Fix3.δμ; linarith)
    have L1 : 1 ≤ q.Λ := le_trans (one_le_pow₀ hq.Df.2) hq.Λ
    have e0 : q.ε₀ ≤ 1/8 := by
      refine hq.e0.2.1.trans ?_
      have : Real.exp (-(4 * q.Λ^2)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by nlinarith)
      refine this.trans ?_
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1:ℝ)
      calc (1/8:ℝ)⁻¹ ≤ (1+1)^4 := by norm_num
        _ ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [hq.e0.1]
  have vt : |y.v / D.τ| ≤ 1/2 := by
    rw [abs_div, abs_of_pos τ0, div_le_iff₀ τ0]
    refine hv.trans ((mul_le_mul_of_nonneg_left a1.le hCy.le).trans (le_of_eq (by field_simp)))
  have mu' : |μ + y.v / D.τ| ≤ 1 := (abs_add_le _ _).trans (by linarith)
  -- the main bound
  set β := Real.sqrt (y.b1^2 + y.b2^2) with hβd
  have β0 : 0 ≤ β := Real.sqrt_nonneg _
  have β2 : β^2 = y.b1^2 + y.b2^2 := Real.sq_sqrt (by positivity)
  have hb1 : |y.b1| ≤ β := Real.abs_le_sqrt (by nlinarith [sq_nonneg y.b2])
  have hb2 : |y.b2| ≤ β := Real.abs_le_sqrt (by nlinarith [sq_nonneg y.b1])
  have k1 := hK q.ε hε ε1 n hT.1 h4 y μ g β β0 hb hb1 hb2 hg mu'
  have k2 := Sk_form hD (tor_ok hT.1 h4) y hb hb1 hb2
  rw [KP_Hmu D q.ε μ y.v n h4] at k1
  have zb := Zex_le (ν := 2*m) (J := J) τ0 k1 k2
  obtain ⟨p1, p2⟩ := Pd_v pref hD (q := q) (μ := μ) (m := m) (v := y.v) (n := n) J0
  have low := z1_low hD q.ε μ y.v n h4 (t := D.τ * J) (by positivity)
  set G := gs (Hmu D (n+1) q.ε (μ + y.v / D.τ)) with hGd
  set V := tvol (n+1) J with hV
  have V0 : 0 < V := by rw [hV]; unfold tvol; positivity
  have Ve : V = dr^2 * J := rfl
  -- lower bound of `P_d(0,v)`
  have τJ : 1 ≤ D.τ * J := by
    have : 1 / D.τ ≤ J := a2.trans Jd
    rw [div_le_iff₀ τ0] at this; linarith
  have PG : -(4 * CG * (D.τ + 1)) / dr ≤ Pd (modelP D pref) q μ m (n+1) J { v := y.v } 0 := by
    have x1 := (hG q.ε hε εG).2 (μ + y.v / D.τ) mu' (n+1) hT.1 h4 (D.τ * J) τJ |>.2
    have x2 := (hG q.ε hε εG).2 μ (by linarith) (n+1) hT.1 h4 (D.τ * J) τJ |>.2
    have x3 := hS.1 (μ + y.v / D.τ) mu'
    have x4 : 0 ≤ ((modelP D pref).lay q.ε (tor (n+1))).pr (D.τ * J) μ 0 0 := by
      have := (Pd_v pref hD (q := q) (μ := μ) (m := m) (v := 0) (n := n) J0)
      have l2 := z1_low hD q.ε μ 0 n h4 (t := D.τ * J) (by positivity)
      have g0 : gs (Hmu D (n+1) q.ε (μ + 0 / D.τ)) ≤ 0 := by
        rw [zero_div, add_zero]
        have h := (h3 q.ε hε ε3 (n+1) inferInstance hT.1 h4 μ (by linarith)).2.1
        have e := eX_le (L := n+1) μ; have e' := EX_le (L := n+1) h4
        have N0 : 0 < Nn (n+1) := Nn_pos
        have := (abs_le.mp h).2
        nlinarith
      have e := this.1.symm.trans (eq_div_of_mul_eq V0.ne' this.2)
      rw [zero_div, add_zero, mul_zero, neg_zero, zero_add, zero_mul, zero_mul, neg_zero, zero_add] at e
      have pos : 0 ≤ 2 * Real.log (z1 D q.ε μ (FHG.tor (n+1)) { v := 0 } 0 (D.τ * J)) / tvol (n+1) J := by
        have : 0 ≤ Real.log (z1 D q.ε μ (FHG.tor (n+1)) { v := 0 } 0 (D.τ * J)) := le_trans (by have : 0 ≤ D.τ * J := by positivity
                                                                                                nlinarith) l2
        positivity
      rw [← e] at pos
      by_contra h; push_neg at h; nlinarith
    rw [p1]
    have r : ((n+1:ℕ):ℝ)⁻¹ + (D.τ * J)⁻¹ ≤ (1 + D.τ⁻¹) / dr := by
      have : (D.τ * J)⁻¹ ≤ (D.τ * dr)⁻¹ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left Jd τ0.le)
      calc _ ≤ dr⁻¹ + (D.τ * dr)⁻¹ := by linarith
        _ = _ := by field_simp
    have r' := mul_le_mul_of_nonneg_left r hCG.le
    have y1 := (abs_le.mp (x1.trans r')).1; have y2 := (abs_le.mp (x2.trans r')).2
    have x5 : -(2 * (CG * ((1 + D.τ⁻¹) / dr))) + m * (y.v / D.τ) ≤ ((modelP D pref).lay q.ε (tor (n+1))).pr (D.τ * J) (μ + y.v / D.τ) 0 0 := by
      have : m * (μ + y.v / D.τ - μ) = m * (y.v / D.τ) := by ring
      rw [this] at x3; linarith
    have x6 := mul_le_mul_of_nonneg_left x5 (by positivity : 0 ≤ 2 * D.τ)
    have x7 : 2 * D.τ * (-(2 * (CG * ((1 + D.τ⁻¹) / dr))) + m * (y.v / D.τ)) = -(4 * CG * (D.τ + 1)) / dr + 2 * m * y.v := by field_simp; ring
    linarith
  have X0 : 0 ≤ y.b1^2 + y.b2^2 + y.s^2 + g := by positivity
  set X := y.b1^2 + y.b2^2 + y.s^2 + g with hX
  have cc : (2 * lgL + D.τ * (2 * C1 + 16) + 4 * CG * (D.τ + 1) + 1) * X ≥ D.τ * (2 * C1 + 16) * X := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hCG.le τ0.le]) X0
  have cd : (2 * lgL + D.τ * (2 * C1 + 16) + 4 * CG * (D.τ + 1) + 1) / dr = 2 * lgL / dr + D.τ * (2 * C1 + 16) / dr + 4 * CG * (D.τ + 1) / dr + 1 / dr := by ring
  have q1 : 0 ≤ 2 * lgL / dr := by positivity
  have q2 : 0 ≤ D.τ * (2 * C1 + 16) / dr := by positivity
  have q3 : 0 ≤ 4 * CG * (D.τ + 1) / dr := by positivity
  have q4 : 0 ≤ 1 / dr := by positivity
  have q5 : 0 ≤ D.τ * (2 * C1 + 16) * X := by positivity
  show Real.log (ZexP D q.ε μ (2*m) (n+1) J y g) / V ≤ _
  rw [cd]
  by_cases hz : ZexP D q.ε μ (2*m) (n+1) J y g = 0
  · rw [hz, Real.log_zero, zero_div]
    have : -(4 * CG * (D.τ + 1)) / dr = -(4 * CG * (D.τ + 1) / dr) := by ring
    linarith
  · have lb : Real.log (ZexP D q.ε μ (2*m) (n+1) J y g) ≤ -(y.v * (2*m) * V) + (2 * dr^2 * lgL + D.τ * J * ((-G + C1 * (β^2 + g) * dr^2) + (-G + C1 * (β^2 + g) * dr^2) + 16 * (y.s^2 + β^2) * dr^2)) := by
      rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr hz), Real.exp_add, Real.exp_add]; exact zb
    have m1 : Real.log (ZexP D q.ε μ (2*m) (n+1) J y g) ≤ (Pd (modelP D pref) q μ m (n+1) J { v := y.v } 0 + D.τ * (2 * C1 + 16) * X + 2 * lgL / dr) * V := by
      have w1 : 2 * dr^2 * lgL ≤ 2 * lgL / dr * V := by
        rw [Ve]; have : 2 * lgL / dr * (dr^2 * J) = 2 * dr * lgL * J := by field_simp
        rw [this]; nlinarith [mul_nonneg (mul_nonneg dp.le l0) (sub_nonneg.mpr Jd)]
      have w2 : D.τ * J * (C1 * (β^2 + g) * dr^2 + C1 * (β^2 + g) * dr^2 + 16 * (y.s^2 + β^2) * dr^2) ≤ D.τ * (2 * C1 + 16) * X * V := by
        have : 2 * C1 * (β^2 + g) + 16 * (y.s^2 + β^2) ≤ (2 * C1 + 16) * X := by rw [β2, hX]; nlinarith [mul_nonneg hC1.le (sq_nonneg y.s)]
        calc _ = D.τ * V * (2 * C1 * (β^2 + g) + 16 * (y.s^2 + β^2)) := by rw [Ve]; ring
          _ ≤ D.τ * V * ((2 * C1 + 16) * X) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      rw [add_mul, add_mul, p2]
      linarith
    rw [div_le_iff₀ V0]; refine m1.trans (mul_le_mul_of_nonneg_right ?_ V0.le); linarith
end
/-- **Lemma G.12** from Theorem G.5 and `Eig12s` (as `FHGR.G12_of`) -/
theorem G12_of_s {M : Model} (hM : 0 < M.τ) (h5 : G_5 M) (h : Eig12s M) : G_12 M := by
  intro hc
  obtain ⟨c5, hc5, C5, hC5, v0, hv0, h5⟩ := h5 hc
  obtain ⟨c1, hc1, C, hC, h⟩ := h
  refine ⟨c1, hc1, C5 + C, by positivity, fun θ h1 h2 => ?_⟩
  obtain ⟨Cθ, hCθ, h5⟩ := h5 θ h1 h2
  refine ⟨Cθ + C, by positivity, fun F hF hθ hτ => ?_⟩
  obtain ⟨t5, h5⟩ := h5 F hF hθ hτ
  obtain ⟨t, h⟩ := h F hF hτ
  refine ⟨t5.sup t, fun Cy hCy => ?_⟩
  obtain ⟨d5, h5⟩ := h5 (Cy / M.τ) (by positivity)
  obtain ⟨d1, h⟩ := h Cy hCy
  have ev : ∀ᶠ d : ℝ in atTop, d ^ (-F.γ) < v0 * M.τ / Cy := (tendsto_rpow_neg_atTop hF.gpos).eventually (gt_mem_nhds (by positivity))
  obtain ⟨d2, h2'⟩ := eventually_atTop.1 (ev.and (eventually_ge_atTop (max d5 4)))
  refine ⟨max d1 ⌈d2⌉₊, fun q hq L₁ g7 μ m d J R hd T I S A y g hg g1 hb hs hv => ?_⟩
  obtain ⟨a1, a2⟩ := h2' d ((Nat.le_ceil d2).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  have d4 : 4 ≤ d := by exact_mod_cast (le_max_right _ _).trans a2
  have dp : (0 : ℝ) < d := by have : (4 : ℝ) ≤ d := by exact_mod_cast d4
                              linarith
  have k := h q hq.right μ m d J d4 ((le_max_left _ _).trans hd) T I S y g ((Real.exp_pos _).le.trans hg) g1 hb hs hv
  have va : |y.v / M.τ| ≤ Cy / M.τ * (d : ℝ) ^ (-F.γ) := by
    rw [abs_div, abs_of_pos hM, div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hv hM.le
  have vk : VOk F q L₁ v0 (Cy / M.τ) d5 d (y.v / M.τ) := by
    unfold VOk; split_ifs
    · refine va.trans ((mul_le_mul_of_nonneg_left a1.le (by positivity)).trans_eq ?_); field_simp
    · exact ⟨va, (le_max_left _ _).trans a2⟩
  have l := (h5 q hq.left L₁ g7 μ m d J R d4 T I S A).2 y.v vk |>.2
  have b0 : 0 ≤ FHG.brk F q L₁ d := by unfold FHG.brk; split_ifs; exacts [hq.e.1.le, le_rfl]
  have g0 : 0 ≤ g := (Real.exp_pos _).le.trans hg
  have e : (Cθ + C) / d = Cθ / d + C / d := by ring
  rw [e]
  nlinarith [mul_nonneg hC5.le (show 0 ≤ y.b1 ^ 2 + y.b2 ^ 2 + y.s ^ 2 + g by positivity), mul_nonneg hC.le (sq_nonneg y.v), mul_nonneg hC.le b0]
end FH.HX.U
#print axioms FH.HX.U.Eig12s_proof
#print axioms FH.HX.U.G12_of_s
