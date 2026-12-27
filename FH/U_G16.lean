/-
FH.U_G16: the derivations of FH.GR_16 for the repaired statements of FH.U_GStmt. Only the declarations that depend on a repaired
definition are restated; the proofs are those of the original files, with the changes forced by the new hypotheses.
No axioms, no `sorry`.
-/
import FH.U_G9
import FH.GR_16
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U
open FH FHG
set_option linter.unusedSectionVars false
variable [Item3]
variable {rk : RankRule} {M : Model} {F : Fix3} {q : Par}
/-- NAMED. REPAIRED: `C_K > 0`. The construction in the proof of G.16 up to and including (G33) and "Injectivity" -/
def Shell16 (rk : RankRule) (M : Model) : Prop := ∀ Cq > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∀ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e →
  e ≤ 1 / 20 → ∀ Ce > 0, ∃ C5 > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d →
  coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce) ≤ er (Real.exp (C5 * D ^ 2 * (1 + (d : ℝ) ^ F.κs + Real.log D))) * ZPhi M F q μ m d d (Fld.of b) (wd F d)
set_option maxHeartbeats 1000000 in
/-- **Theorem G.16** -/
theorem G16_of (h9 : G_9 rk M) (sh : Shell16 rk M) : G_16 rk M := by
  intro Cq hCq F hF hτ s₀
  obtain ⟨C9, -, h9⟩ := h9
  obtain ⟨CK, hCK, t1, h9⟩ := h9 F hF hτ s₀
  obtain ⟨t2, k0, sh⟩ := sh Cq hCq F hF hτ s₀ CK hCK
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

end FHGR.U
#print axioms FHGR.U.G16_of
