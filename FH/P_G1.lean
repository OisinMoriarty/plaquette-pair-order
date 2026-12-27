/-
FH.P_G1: fields `g9.pbd` and `g9.g1` for the definite model.
* `Pbd_of`: `Pbd M` for every model with `M.Ok` and `PureNear` (which follows from `tie`, `g1`, `g4`); `modelP_pbd`: from `G_1 (modelP D pref)` and `G_4` only.
* `modelP_G1per`: `G1per` from `G_1 (modelP D pref)` only; the case `τJ < 1`, not covered by G.1 (`1 ≤ β`), is supplied by `-β min K ≤ log Tr e^{-βK} ≤ log dim - β min K`.
No axioms, no `sorry`.
-/
import FH.P_Id19
import FH.GR_17
import FH.HX_SF

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX

/-- `|μ| ≤ 1` for the slopes of the window, once `D_f ≥ 2 c_μ` -/
lemma mu_le {M : FHG.Model} (hM : M.Ok) {F : FHG.Fix3} (hF : F.Ok) {t : FHG.Thr} (ht : 2 * M.cμ ≤ t.Df0) {q : FHG.Par} (hq : q.Ok F t) {D μ : ℝ} (hD : 1 ≤ D) (h : FHG.InI M F q D μ) : |μ| ≤ 1 := by
  have c0 := hM.pos.2.2.2.2
  have e0 := hq.e0.1
  have : D ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by have := hF.gpos; unfold FHG.Fix3.δμ; linarith)
  have := mul_le_mul_of_nonneg_left this (mul_pos c0 e0).le
  have k : |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * D ^ (-F.δμ) := h
  have a : q.ε₀ * (2 * M.cμ) ≤ q.ε₀ * q.Df := mul_le_mul_of_nonneg_left (ht.trans hq.Df.1) e0.le
  linarith [hq.e0.2.2]
/-- **`Pbd`** from the comparison with the pure layer -/
theorem Pbd_of {M : FHG.Model} (hM : M.Ok) {gX : ℝ → ℝ} {C K em : ℝ} (hem : 0 < em) (h : FH.T.PureNear M gX C K em) : FHGR.Pbd M := by
  have τ0 := hM.pos.1
  have C0 := h.C0; have K0 := h.K0; have g0 := h.pos
  refine ⟨2 * M.τ * (gX 0 + 1 + K + C * em), by positivity, fun F hF hτ => ⟨⟨2 * M.cμ, fun _ _ _ _ => 0, em, hem⟩, fun q hq D μ m hD hμ => ?_⟩⟩
  have m1 := mu_le hM hF le_rfl hq hD hμ
  have n := abs_le.1 (h.near q.ε μ hq.e.1 hq.e.2.2.2 m1)
  have u := h.up μ m1; have l := h.half μ m1
  have a := abs_le.1 m1
  have s : μ ^ 2 ≤ 1 := by nlinarith
  have s' := mul_le_mul_of_nonneg_left s K0
  have ce := mul_le_mul_of_nonneg_left hq.e.2.2.2 C0
  show |2 * F.X.P₀.τ * FHG.pinf M q.ε μ| ≤ _
  rw [hτ, abs_mul, abs_of_pos (by linarith : 0 < 2 * M.τ)]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
theorem modelP_pbd {D : Local} (hD : D.Good) (pref) (g1 : FHG.G_1 (modelP D pref)) (g4 : FHG.G_4) : FHGR.Pbd (modelP D pref) := by
  obtain ⟨gX, C, K, em, hem, h⟩ := near_of_TieS hD le_rfl (modelP_TieS D pref) g1 g4
  exact Pbd_of (modelP_Ok hD pref) hem h

lemma card_Loc : Fintype.card Loc = 256 := by
  have : Fintype.card Loc = 2 ^ (4 * 2) := by unfold Loc; rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]; rfl
  rw [this]; norm_num
/-- one-layer pressure at two temperatures, no restriction on `β` from below -/
lemma pr_low (D : Local) (ε μ : ℝ) (s : FHG.Shape) (hN : 0 < s.N) {β : ℝ} (hβ : 0 < β) :
    ∃ e : ℝ, ∀ β, 0 < β → e ≤ (layP D ε s).pr β μ 0 0 ∧ (layP D ε s).pr β μ 0 0 ≤ e + Real.log 256 / β := by
  let H := -KP D ε μ s ⟨0, 0, 0, 0, true⟩ 0
  have hH : Herm H := KP_herm D ε μ s 0 0 0 true
  have e : ∀ β, FHG.trE β ((layP D ε s).K μ 0 0) = pf β H := fun β => by
    have := layP_trE D ε μ 0 0 β s
    rw [zero_div, add_zero] at this; rw [this]; exact z1_pf D ε μ s 0 0 0 β true
  have cd : Real.log (Fintype.card (s.V → Loc)) = s.N * Real.log 256 := by
    have : Fintype.card (s.V → Loc) = 256 ^ (s.a * s.b) := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_Loc]
    rw [this]; push_cast; rw [Real.log_pow]; push_cast; rfl
  refine ⟨-gs H / s.N, fun β hβ => ?_⟩
  have b := pf_bd hH hβ
  rw [cd] at b
  unfold FHG.Layer.pr; rw [e]
  have p : 0 < β * s.N := by positivity
  constructor
  · rw [div_le_div_iff₀ hN p]; nlinarith [b.1]
  · rw [div_le_iff₀ p]
    have : (-gs H / s.N + Real.log 256 / β) * (β * s.N) = s.N * Real.log 256 - β * gs H := by field_simp; ring
    rw [this]; exact b.2
/-- **`G1per`** from Lemma G.1 -/
theorem modelP_G1per {D : Local} (hD : D.Good) (pref) (g1 : FHG.G_1 (modelP D pref)) : FHGR.G1per (modelP D pref) := by
  obtain ⟨e1, he1, C, hC, g⟩ := g1
  have τ0 := hD.τpos
  have l0 : 0 ≤ Real.log 256 := Real.log_nonneg (by norm_num)
  refine ⟨2 * D.τ * C + 4 * C + 4 * Real.log 256, by positivity, fun F hF hτ => ⟨⟨2, fun _ _ _ _ => 0, e1, he1⟩, fun q hq μ m d J hd hT hμ => ?_⟩⟩
  have hM := modelP_Ok hD pref
  have m1 := mu_le hM hF (by show 2 * (1:ℝ) ≤ 2; norm_num) hq (by exact_mod_cast (by omega : 1 ≤ d)) hμ
  obtain ⟨-, g2⟩ := g q.ε hq.e.1 hq.e.2.2.2
  have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have Jd := hT.2.2.1
  have Jp : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have JC := hT.2.2.2
  have Cp1 := hF.cp
  have tp : 0 < D.τ * J := by positivity
  set p := FHG.pinf (modelP D pref) q.ε μ with hp
  set l := layP D q.ε (FHG.tor d) with hl
  have g3 : ∀ β, 1 ≤ β → |l.pr β μ 0 0 - p| ≤ C * ((d:ℝ)⁻¹ + β⁻¹) := fun β hβ => (g2 μ m1 d hT.1 hd β hβ).2
  have N0 : 0 < (FHG.tor d).N := by show 0 < (d:ℝ) * d; positivity
  -- the trace
  have P : FHG.tvol d J * FHG.Pd (modelP D pref) q μ m d J FHG.Fld.zero 0 = 2 * (D.τ * J * (d:ℝ)^2 * l.pr (D.τ * J) μ 0 0) := by
    have V : FHG.tvol d J ≠ 0 := by unfold FHG.tvol; positivity
    show _ * (Real.log (ZexP D q.ε μ (2 * m) d J FHG.Fld.zero 0) / _) = _
    rw [mul_div_cancel₀ _ V]
    have e := layP_trE D q.ε μ 0 0 (D.τ * J) (FHG.tor d)
    rw [zero_div, add_zero] at e
    refine (log_ZexP D q.ε μ (2 * m) d J FHG.Fld.zero 0 rfl (z1_pos D q.ε μ (FHG.tor d) 0 0 0 (D.τ * J) true).ne').trans ?_
    show -((0:ℝ) * _ * _) + 2 * Real.log (z1 D q.ε μ (FHG.tor d) { v := 0 } 0 (D.τ * J)) = _
    rw [← e]; unfold FHG.Layer.pr
    have N : (FHG.tor d).N = (d:ℝ) * d := rfl
    rw [N]; field_simp; ring
  have Q : (FHG.prm (modelP D pref) F q μ m).p * FHG.tvol d J = 2 * (D.τ * J * (d:ℝ)^2 * p) := by
    show 2 * F.X.P₀.τ * p * ((d:ℝ)^2 * J) = _; rw [show F.X.P₀.τ = D.τ from hτ]; ring
  rw [P, Q, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < D.τ * J * (d:ℝ)^2), abs_two]
  -- the bound on `β |pr - p|`
  have key : D.τ * J * |l.pr (D.τ * J) μ 0 0 - p| ≤ D.τ * C * F.Cp + 2 * C + 2 * Real.log 256 := by
    have r1 : (J:ℝ) * (d:ℝ)⁻¹ ≤ F.Cp := by rw [← div_eq_mul_inv, div_le_iff₀ dp]; exact JC
    have r2 := mul_le_mul_of_nonneg_left r1 (mul_pos τ0 hC).le
    by_cases h1 : 1 ≤ D.τ * J
    · have a := mul_le_mul_of_nonneg_left (g3 _ h1) tp.le
      have e : D.τ * J * (C * ((d:ℝ)⁻¹ + (D.τ * J)⁻¹)) = D.τ * C * (J * (d:ℝ)⁻¹) + C := by field_simp
      rw [e] at a; linarith
    · have h1' : D.τ * J ≤ 1 := (not_le.1 h1).le
      obtain ⟨e, he⟩ := pr_low D q.ε μ (FHG.tor d) N0 one_pos
      have a := abs_le.1 (g3 1 le_rfl)
      obtain ⟨b1, b2⟩ := he 1 one_pos
      obtain ⟨c1, c2⟩ := he _ tp
      have di : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have k1 := mul_le_mul_of_nonneg_left di hC.le
      rw [div_one] at b2; rw [inv_one] at a
      have m0 : D.τ * J * (Real.log 256 / (D.τ * J)) = Real.log 256 := by field_simp
      have bd : |l.pr (D.τ * J) μ 0 0 - p| ≤ Real.log 256 / (D.τ * J) + (2 * C + Real.log 256) := by
        have pz : 0 ≤ Real.log 256 / (D.τ * J) := by positivity
        have c1' : e ≤ l.pr (D.τ * J) μ 0 0 := c1
        have c2' : l.pr (D.τ * J) μ 0 0 ≤ e + Real.log 256 / (D.τ * J) := c2
        have b1' : e ≤ l.pr 1 μ 0 0 := b1
        have b2' : l.pr 1 μ 0 0 ≤ e + Real.log 256 := b2
        rw [abs_le]; constructor <;> nlinarith [a.1, a.2]
      have z := mul_le_mul_of_nonneg_left bd tp.le
      rw [mul_add, m0] at z
      have w := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ 2 * C + Real.log 256)
      have y : 0 ≤ D.τ * C * F.Cp := by positivity
      linarith
  have fin := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * (d:ℝ)^2)
  have w : (2 * C + 2 * Real.log 256) ≤ (2 * C + 2 * Real.log 256) * F.Cp := le_mul_of_one_le_right (by positivity) Cp1
  have w' := mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2 * (d:ℝ)^2)
  calc _ = 2 * (d:ℝ)^2 * (D.τ * J * |l.pr (D.τ * J) μ 0 0 - p|) := by ring
    _ ≤ _ := fin
    _ ≤ _ := by nlinarith
end FH.P
#print axioms FH.P.modelP_pbd
#print axioms FH.P.modelP_G1per
