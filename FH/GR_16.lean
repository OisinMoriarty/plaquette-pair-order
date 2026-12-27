/-
FH.GR_16: **Theorem G.16** from its construction (named `Shell16`: parity, cells, gaps (G33), potentials by C.13 and C.12(b), injectivity) and Theorem
G.9(b),(c). Proved: the hypotheses of G.9 at `(y,g) = ((b,v,0), w_d)`, the passage from `Z^Φ_per` to `V_dP_d` and to `V_dP_d^+`, the final exponent, and the
pin factor `(z₀/w_d)^M e^{Cε₀M} ≤ 1`. No axioms, no `sorry`.
-/
import FH.GR_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR
open FH FHG
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}

/-- NAMED. The construction in the proof of G.16 up to and including (G33) and "Injectivity" -/
def Shell16 (rk : RankRule) (M : Model) : Prop := ∀ Cq > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ CK : ℝ, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e →
  e ≤ 1 / 20 → ∀ Ce > 0, ∃ C5 > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d →
  coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce) ≤ er (Real.exp (C5 * D ^ 2 * (1 + (d : ℝ) ^ F.κs + Real.log D))) * ZPhi M F q μ m d d (Fld.of b) (wd F d)

/-- "the factor `(z₀/w_d)^M e^{Cε₀M}` is at most 1 for large `D`, by (G30)"; at `z₀ = 0` only `M = 0` occurs -/
theorem pin16 {κ κ' : ℝ} (h0 : 0 < κ) (h : κ < κ') (C : ℝ) : ∃ D0 : ℝ, ∀ D d z0 : ℝ, D0 ≤ D → 1 ≤ d → d ≤ D → 0 ≤ z0 → z0 ≤ Real.exp (-(D ^ κ')) → ∀ n : ℕ,
    (z0 / Real.exp (-(d ^ κ))) ^ n * Real.exp (C * n) ≤ 1 := by
  obtain ⟨D0, hD⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (show 0 < κ' - κ by linarith)).eventually_ge_atTop (1 + |C|))
  refine ⟨max D0 1, fun D d z0 h1 h2 h3 h4 h5 n => ?_⟩
  have D1 : 1 ≤ D := (le_max_right _ _).trans h1
  have a := hD D ((le_max_left _ _).trans h1)
  have b : z0 / Real.exp (-(d ^ κ)) * Real.exp C ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have k1 : d ^ κ ≤ D ^ κ := Real.rpow_le_rpow (by linarith) h3 h0.le
    have k2 : D ^ κ' = D ^ (κ' - κ) * D ^ κ := by rw [← Real.rpow_add (by linarith)]; ring_nf
    have k3 : 1 ≤ D ^ κ := Real.one_le_rpow D1 h0.le
    have := le_abs_self C
    rw [k2]; nlinarith [mul_le_mul_of_nonneg_right a (show 0 ≤ D ^ κ by linarith), mul_le_mul_of_nonneg_left k3 (abs_nonneg C)]
  have e : (z0 / Real.exp (-(d ^ κ))) ^ n * Real.exp (C * n) = (z0 / Real.exp (-(d ^ κ)) * Real.exp C) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  rw [e]; exact pow_le_one₀ (by positivity) b

/-- exponents of (G32) -/
theorem exp16 {C5 D d κ : ℝ} (hC : 0 < C5) (hD : 2 ≤ D) (h0 : 0 < d) (h1 : d ≤ D) (hκ : 0 < κ) :
    C5 * D ^ 2 * (1 + d ^ κ + Real.log D) + 2 ≤ (3 * C5 + 2) * D ^ (2 + κ) * Real.log (2 * D) := by
  have D0 : 0 < D := by linarith
  have l1 : 1 ≤ Real.log (2 * D) := by
    have a1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have a2 := Real.log_le_log (show (0 : ℝ) < 2 ^ 2 by norm_num) (show (2 : ℝ) ^ 2 ≤ 2 * D by linarith)
    rw [Real.log_pow] at a2; push_cast at a2; norm_num at a1 a2 ⊢; linarith
  have l2 : Real.log D ≤ Real.log (2 * D) := Real.log_le_log D0 (by linarith)
  have l3 : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have k1 : 1 ≤ D ^ κ := Real.one_le_rpow (by linarith) hκ.le
  have k2 : d ^ κ ≤ D ^ κ := Real.rpow_le_rpow h0.le h1 hκ.le
  have e : D ^ (2 + κ) = D ^ 2 * D ^ κ := by rw [Real.rpow_add D0, Real.rpow_two]
  set X := D ^ κ * Real.log (2 * D) with hX
  have x1 : 1 ≤ X := by rw [hX]; nlinarith
  have x2 : d ^ κ ≤ X := by rw [hX]; nlinarith
  have x3 : Real.log D ≤ X := by rw [hX]; nlinarith
  have D2 : 1 ≤ D ^ 2 := one_le_pow₀ (by linarith)
  have p1 := mul_le_mul_of_nonneg_left (show 1 + d ^ κ + Real.log D ≤ 3 * X by linarith) (show 0 ≤ C5 * D ^ 2 by positivity)
  have p2 : 1 ≤ D ^ 2 * X := one_le_mul_of_one_le_of_one_le D2 x1
  rw [e, show (3 * C5 + 2) * (D ^ 2 * D ^ κ) * Real.log (2 * D) = 3 * C5 * (D ^ 2 * X) + 2 * (D ^ 2 * X) by rw [hX]; ring]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem G.16** -/
theorem G16_of (h9 : G_9 rk M) (sh : Shell16 rk M) : G_16 rk M := by
  intro Cq hCq F hF hτ s₀
  obtain ⟨C9, -, h9⟩ := h9
  obtain ⟨CK, hCK, t1, h9⟩ := h9 F hF hτ s₀
  obtain ⟨t2, k0, sh⟩ := sh Cq hCq F hF hτ s₀ CK
  refine ⟨CK, hCK, t1.sup t2, k0, fun κ' hκ' Cy hCy e e0 e1 Ce hCe => ?_⟩
  obtain ⟨C5, hC5, D5, sh⟩ := sh κ' hκ' Cy hCy e e0 e1 Ce hCe
  obtain ⟨d9, h9⟩ := h9 Cy hCy 3
  have γ0 := hF.gpos
  have κ0 : 0 < F.κs := by have := hF.x.g11.1; unfold Fix3.κs; have : 0 < F.σ := hF.x.g11.1; linarith
  -- `w_d ≤ 2 d^{-γ}`
  obtain ⟨dw, hw⟩ : ∃ dw : ℝ, ∀ d : ℝ, dw ≤ d → wd F d ≤ 2 * d ^ (-F.γ) := by
    have h := (tendsto_rpow_neg_atTop (y := 1) one_pos)
    have e2 : ∀ᶠ d : ℝ in atTop, F.γ * Real.log d ≤ d ^ F.κs := by
      have := (isLittleO_log_rpow_atTop κ0).bound (show 0 < 1 / F.γ by positivity)
      filter_upwards [this, eventually_ge_atTop 1] with d h1 h2
      rw [Real.norm_of_nonneg (Real.log_nonneg h2), Real.norm_of_nonneg (by positivity)] at h1
      calc F.γ * Real.log d ≤ F.γ * (1 / F.γ * d ^ F.κs) := mul_le_mul_of_nonneg_left h1 γ0.le
        _ = _ := by field_simp
    obtain ⟨dw, h⟩ := eventually_atTop.1 (e2.and (eventually_gt_atTop 0))
    refine ⟨dw, fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := h d hd
    have : wd F d ≤ d ^ (-F.γ) := by
      have e3 : d ^ (-F.γ) = Real.exp (Real.log d * -F.γ) := Real.rpow_def_of_pos h2 _
      unfold wd; rw [e3]; exact Real.exp_le_exp.2 (by linarith)
    have : 0 ≤ d ^ (-F.γ) := by positivity
    linarith
  refine ⟨3 * C5 + 2, by positivity, max (max D5 ((512 + 2 * k0 * b₀) / e)) (max (2 * d9) (max (2 * dw) 8)), fun q hq μ m Q' D z0 b d hD c' l1 l2 l3 tz hd hb hg H9 => ?_⟩
  simp only [max_le_iff] at hD
  obtain ⟨⟨D1, D2⟩, D3, D4, D8⟩ := hD
  have S := sh q hq.right μ m Q' D z0 b d D1 c' l1 l2 l3 tz hd hb hg H9
  have kk : (0 : ℝ) ≤ 2 * k0 * b₀ := by positivity
  rw [div_le_iff₀ e0] at D2
  have dr : (d : ℝ) = Q'.s + 2 * k0 * b₀ := by rw [hd, ← l1]; push_cast; ring
  have Dp : 0 < D := by linarith
  have dD : (d : ℝ) ≤ D := by rw [dr]; nlinarith
  have d2 : D / 2 ≤ d := by rw [dr]; nlinarith
  have d1 : (4 : ℝ) ≤ d := by linarith
  have bd : n3 b ≤ Cy * (d : ℝ) ^ (-F.γ) := hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) dD (by linarith)) hCy.le)
  obtain ⟨A, B, -⟩ := h9 q hq.left μ m d d (by exact_mod_cast (show (d9 : ℝ) ≤ d by linarith)) H9
  have nm : (Fld.of b).nm = n3 b := by
    unfold Fld.nm Fld.of n3; congr 1; simp [Fin.sum_univ_three]
  obtain ⟨-, x0, z1, z2, r, -⟩ := A (wd F d) (Fld.of b) ⟨le_rfl, hw d (by linarith)⟩ (by rw [nm]; exact bd)
  have B := B b bd
  set V := tvol d d with hV
  have V3 : V = (d : ℝ) ^ 3 := by rw [hV]; unfold tvol; ring
  have dp : (0 : ℝ) < d := by linarith
  have V0 : 0 < V := by rw [V3]; positivity
  set ZP := (ZPhi M F q μ m d d (Fld.of b) (wd F d)).toReal with hZP
  have zp : 0 < ZP := ENNReal.toReal_pos z1 z2
  have dn : (d : ℝ) ^ (-((3 : ℕ) : ℝ)) = V⁻¹ := by rw [Real.rpow_neg dp.le, Real.rpow_natCast, V3]
  rw [dn] at r B
  have V2 : V⁻¹ ≤ 1 / 2 := by
    rw [V3, one_div]; refine inv_anti₀ two_pos ?_
    calc (2 : ℝ) ≤ 4 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) d1 3
  have lg : Real.log ZP ≤ V * Pd M q μ m d d (Fld.of b) (wd F d) + 1 := by
    have r1 := (abs_le.1 r).1
    have r2 : ZP / 2 ≤ M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d) := by
      have : 1 / 2 ≤ M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d) / ZP := by linarith
      rw [le_div_iff₀ zp] at this; linarith
    have r3 := Real.log_le_log (by positivity) r2
    rw [Real.log_div zp.ne' two_ne_zero] at r3
    have r4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have e1 : V * Pd M q μ m d d (Fld.of b) (wd F d) = Real.log (M.Zex q.ε μ (2 * m) d d (Fld.of b) (wd F d)) := by unfold Pd; rw [← hV]; field_simp
    rw [e1]; linarith
  have ze : ZPhi M F q μ m d d (Fld.of b) (wd F d) = er (Real.exp (Real.log ZP)) := by rw [Real.exp_log zp, hZP]; exact (ENNReal.ofReal_toReal z2).symm
  rw [ze, er_exp_add] at S
  have ex := exp16 (κ := F.κs) hC5 (show 2 ≤ D by linarith) dp dD κ0
  have u1 := upper_of_le S
  refine ⟨upper.mono u1 (by linarith), upper.mono u1 ?_⟩
  have : V * Pd M q μ m d d (Fld.of b) (wd F d) ≤ V * Pp M F q μ m d d b + 1 := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 B).2 V0.le
    rw [mul_inv_cancel₀ V0.ne'] at this; linarith
  linarith

end FHGR
#print axioms FHGR.pin16
#print axioms FHGR.G16_of
