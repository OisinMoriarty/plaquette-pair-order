/-
FH.HX_XM: the field `h15` of FH.R5_All: `H15x rk D M` for EVERY rank rule and every `M` with `M.Ok`, from `H15F`. Used of the hypotheses: only the window (J1) (`|μ| ≤ 2 c_μ ε₀`, small by the
choice of `D_f`), `ε ≤ em`, and (H1). Theorem G.10 at `L`, the prefix of C.11, records and admission are not used.
-/
import FH.HX_XL
import FH.X_HG
import FH.P_G1
import FH.P_Model

noncomputable section
namespace FH.HX.Pe
open FH FHG FH.HI FH.HR FH.T.U FH.HX FH.T.U.X
variable [FHGR.U.Item3]
omit [FHGR.U.Item3] in
/-- the window (J1) is as small as wanted, by the threshold for `D_f` -/
lemma mu_small {M : FHG.Model} (hM : M.Ok) {F : FHG.Fix3} (hF : F.Ok) {x : ℝ} (hx : 0 < x) {t : FHG.Thr} (ht : 2 * M.cμ / x ≤ t.Df0) {q : FHG.Par} (hq : q.Ok F t) {L μ : ℝ} (hD : 1 ≤ L) (h : FHG.InI M F q L μ) : |μ| ≤ x := by
  have c0 := hM.pos.2.2.2.2
  have e0 := hq.e0.1
  have : L ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by have := hF.gpos; unfold FHG.Fix3.δμ; linarith)
  have := mul_le_mul_of_nonneg_left this (mul_pos c0 e0).le
  have k : |μ| ≤ M.cμ * q.ε₀ + M.cμ * q.ε₀ * L ^ (-F.δμ) := h
  rw [div_le_iff₀ hx] at ht
  have a : q.ε₀ * (2 * M.cμ) ≤ q.ε₀ * (q.Df * x) := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hq.Df.1 hx.le)) e0.le
  have b : q.ε₀ * q.Df * x ≤ 1 * x := mul_le_mul_of_nonneg_right hq.e0.2.2 hx.le
  linarith
/-- **field `h15`** -/
theorem H15x_proof {D : Local} (hD : D.Good) (rk : FHG.RankRule) {M : FHG.Model} (hM : M.Ok) : H15x rk D M := fun CT hCT => by
  obtain ⟨K, -, x1, hx, L1, H⟩ := H15F hD hCT.le
  refine ⟨K, fun F hF hτ => ?_⟩
  refine ⟨⟨2 * M.cμ / x1, fun _ _ _ _ => 0, x1, hx⟩, fun q => ⟨max L1 1, fun ε ok L nz ev hL μ hS β hA hr h1 => ?_⟩⟩
  obtain ⟨-, m, hI, -⟩ := hS
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  exact H ε ok.e.1 ok.e.2.2.2 L nz ev ((le_max_left _ _).trans hL) μ (mu_small hM hF.ok hx (q := { q with ε := ε }) le_rfl ok L1' hI) β hr.1 h1
/-- the instance of FH.R5_All, any prefix -/
theorem h15_modelP {D : Local} (hD : D.Good) (rk : FHG.RankRule) (pref) : H15x rk D (FH.P.modelP D pref) := H15x_proof hD rk (FH.P.modelP_Ok hD pref)
end FH.HX.Pe
#print axioms FH.HX.Pe.H15x_proof
#print axioms FH.HX.Pe.h15_modelP
