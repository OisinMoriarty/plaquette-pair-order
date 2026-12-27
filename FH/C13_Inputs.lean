/-
Comparing a positive pin rate with zero, on the common stages only.
-/
import FH.C13_Weak
import FH.RS16_Rate
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

open FH.RiskC
variable [FHGR.U.Item3]

/-- The common-window part of C.13, stated before either field transfer. -/
def Common (rk : FHG.RankRule) (M : FHG.Model) : Prop :=
  ∀ Cl > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ →
  ∀ χ > (0:ℝ), ∀ c > (0:ℝ), ∀ p ≥ (0:ℝ), ∃ t : Thr, ∃ u₀ : ℝ,
  ∀ q : Par, q.Ok F t → ∀ μ m D u g, 1 ≤ D → InI M F q D μ → FHG.Sub M q.ε μ m →
  u₀ ≤ u → 0 ≤ g → g ≤ Real.exp (-(c*u^χ)) →
  (∀ i < stop F q u, FHGR.U.LC rk M F q μ m i g (q.Λ + 1) 1 Cl ∧ FHGR.U.LC rk M F q μ m i 0 (q.Λ + 1) 1 Cl) →
  Delta (u^(-p)/3) (M.pref F q μ (stop F q u) FHG.Fld.zero g)
    (M.pref F q μ (stop F q u) FHG.Fld.zero 0)

theorem xi_pos (hF : Adm3 F) : 0 < F.ξ := by
  have a := hF.x.g11
  unfold Fix3.ξ
  linarith [a.1,a.2.2.2.2.2.1]

omit [Item3] in
theorem cs_pos (F : FHG.Fix3) : 0 < FHG.cstar F.X.P₀ := by
  unfold FHG.cstar
  exact Real.rpow_pos_of_pos (by positivity) _

omit [Item3] in
theorem rate_bound (g0 : 0 < g) (u0 : 0 ≤ u)
    (h : FHG.cstar F.X.P₀*u^F.ξ ≤ Real.log (1/g)) :
    g ≤ Real.exp (-(FHG.cstar F.X.P₀*u^F.ξ)) ∧ g ≤ 1 := by
  have hc := cs_pos F
  have e : Real.log g ≤ -(FHG.cstar F.X.P₀*u^F.ξ) := by
    rw [one_div, Real.log_inv] at h; linarith
  have g' := Real.exp_le_exp.mpr e
  rw [Real.exp_log g0] at g'
  exact ⟨g',g'.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))⟩

theorem inp_range (hF : Adm3 F) (u0 : 0 ≤ u)
    (h : FHG.cstar F.X.P₀*u^F.ξ ≤ Real.log (1/g))
    (hCK : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK) : u ≤ CK * Real.log (1/g)^(1/F.ξ) := by
  have cs := cs_pos F
  have xi := xi_pos hF
  have l0 : 0 ≤ Real.log (1/g) := le_trans (by positivity) h
  have h1 : u ^ F.ξ ≤ 1 / FHG.cstar F.X.P₀ * Real.log (1/g) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ cs]; linarith
  have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / F.ξ by positivity)
  rw [← Real.rpow_mul u0, mul_one_div_cancel xi.ne', Real.rpow_one, Real.mul_rpow (by positivity) l0] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right hCK (by positivity))

theorem enlarge (hF : F.Ok) (hr : 0 < q.R₀)
    (h : FHGR.C17 M F q C μ i y g) (hc : C ≤ C17c) : FHGR.C17 M F q C17c μ i y g := by
  obtain ⟨B,p,a⟩ := h
  refine ⟨B,p,fun z S hs => (a z S hs).trans ?_⟩
  have b := Rj_pos hF hr i
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (Real.exp_pos _).le

#print axioms inp_range
end FH.C13
