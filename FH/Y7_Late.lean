/-
FH.Y7_Late. The actual field size and both late-stage errors cost at most one third of the per-cell allowance each.
-/
import FH.Y7_Early
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal
open FH FH.HX.Cu FH.BR FH.C13 FHG FHGR.U FHGR.U.W FHGR.U.X
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {D C μ m g s₀ C₁₇ CK Cl Cy u a b ε : ℝ} {j J i d : ℕ} {y : FHG.Fld}
    {Φ Ψ Υ : FHG.MPot} {Q : Box}

theorem late [Item3] (hF : Adm3 F) (C : ℝ) :
    ∀ᶠ u : ℝ in atTop, ∀ (q : Par) (M : Model) (μ g : ℝ) (y : FHG.Fld) (j : ℕ),
      0 < q.R₀ →
      (∀ i < j, Real.log (2+u)^F.M₀ < Rj F q i → FHGR.C17 M F q C μ i y g) →
      FDiff (u^(-(2:ℝ))/3) (M.pref F q μ j y g) (M.pref F q μ (min j (stop F q u)) y g) := by
  filter_upwards [FH.Y7.tails C hF (by norm_num : (0:ℝ) ≤ 2),eventually_gt_atTop 0] with u a h
  intro q M μ g y j hr r
  rcases le_total j (stop F q u) with e|e
  · rw [min_eq_left e]
    exact (FDiff.refl _).mono (by positivity)
  rw [min_eq_right e]
  exact a q M μ g y j hr e r

theorem above (hF : F.Ok) : ∀ᶠ u : ℝ in atTop, 1 ≤ FHG.cstar F.X.P₀ * u^F.ξ := by
  have s := Gc7.cs F
  filter_upwards [(tendsto_rpow_atTop (FHGR.exps9 hF).2.1).eventually_ge_atTop
    (1 / FHG.cstar F.X.P₀)] with u p
  rw [mul_comm]
  exact (div_le_iff₀ s).mp p

theorem price (hF : F.Ok) (c : 0 < Cy) (h : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK) :
    ∀ᶠ d : ℕ in atTop, ∀ g y u, FHGR.G11 F d g → FHG.Fld.nm y ≤ Cy*(d:ℝ)^(-F.γ) →
    1 ≤ u → 1 ≤ FHG.cstar F.X.P₀ * u^F.ξ → FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g) →
    y.nm ≤ u^(-(2:ℝ))/3 := by
  filter_upwards [Gc7.tiny hF h c one_pos] with d a
  intro g y u hg hy hu l0 l
  have r := a g y u hg hy hu l
  have u0 := zero_lt_one.trans_le hu
  have y0 : 0 ≤ y.nm := Real.sqrt_nonneg _
  have b : 3*u^2 ≤ (10*1+64)*(Real.log (1/g)*u^3) := by
    have p := pow_le_pow_right₀ hu (by decide : (2:ℕ) ≤ 3)
    linarith only [p,sq_nonneg u,mul_le_mul_of_nonneg_right (l0.trans l) (show 0 ≤ u^3 by positivity)]
  rw [Real.rpow_neg u0.le,Real.rpow_two,← one_div,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  linarith only [r,mul_le_mul_of_nonneg_left b y0]

#print axioms late
#print axioms price
end FH.Y7
