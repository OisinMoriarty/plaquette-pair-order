/-
The D.9 cyclic gap estimate for the genuine periodic law. In fact the mean charge is at most one for sufficiently large periods.
-/
import FH.DT_Poly
import FH.DT_Power
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter

variable {P P₀ : Params} {c : DConst} {A : PriorPreds}
  {Φp : State → ℕ → FHG.MPot} {C : ℝ}

theorem aperture_polynomial (hσ : 0 < P.σ) (hk : 0 < P.K) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, qpr P d * (C * d^k) ≤ 1 := by
  let t := (2 * (P.K:ℝ)^2)^(-(4*P.σ))
  have t0 : 0 < t := by unfold t; positivity
  have l := ev_ln (show 0 < 4*P.σ by positivity) (show 0 ≤ ((k+1:ℕ):ℝ)/t by positivity)
  filter_upwards [eventually_ge_atTop C,l] with d hd lg
  have d0 := hC.trans_le hd
  have kl : ((k+1:ℕ):ℝ) * Real.log d ≤ t * d^(4*P.σ) := by
    rw [div_mul_eq_mul_div] at lg
    apply (div_le_iff₀' t0).1
    linarith
  have u : qpr P d ≤ 1/d^(k+1) := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg kl)) (le_of_eq ?_)
    rw [Real.exp_neg,← Real.log_pow,Real.exp_log (by positivity),one_div]
  refine (mul_le_mul_of_nonneg_right u (show 0 ≤ C*d^k by positivity)).trans ?_
  rw [pow_succ]; field_simp
  exact hd

theorem gap_law (hk : 0 < P₀.K) (c : DConst) (C₂ : ℝ) :
    ∃ d₀ : ℝ, ∀ S D, SOk P₀ c S → SPrior_D A c S D → ∀ m : ℕ,
      0 < m → b₀ ∣ m → d₀ ≤ m → FHG.PotOkM S.P.ε₀ (Φp S m) →
      ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1/2 →
      ∀ A' : ℝ, A' ≤ C₂ * (m:ℝ)^3 → lower (S.P.p*(m:ℝ)^3 - A') (Zper S.P (tor Φp S) m w) →
        ZperF S.P (tor Φp S) m w (gapX S.P m) ≤ Zper S.P (tor Φp S) m w := by
  by_cases hσ : 0 < P₀.σ
  · obtain ⟨H,e⟩ := pow_unbounded_of_one_lt (4*(2*Real.exp costTime)^2) (one_lt_two (α := ℝ))
    have ha : Amp costTime H := e.le
    have c0 := gapC_pos H
    have b0 := polyC_pos P₀ c C₂ (deg H)
    obtain ⟨d₀,h⟩ := eventually_atTop.1 (aperture_polynomial hσ hk (mul_pos c0 b0) (3*deg H+1))
    refine ⟨d₀,fun S D hs pr m hm hd hb pf w hw A' a low => ?_⟩
    have q0 : 0 < qpr S.P m := Real.exp_pos _
    refine (gap_poly pf hd hm _ w ha).trans ((mul_le_mul_left' (poly_bound hd hm hw hs pr pf a low (deg H)) _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_of_le_one_left' ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h _ hb))
    unfold qpr
    rw [hs.same.σ,hs.same.K,pow_succ]
    ring
  · exact ⟨0,fun _ _ hs => False.elim (hσ (hs.same.σ ▸ hs.exp.σpos))⟩

end Alter
end FH.DT
#print axioms FH.DT.Alter.gap_law
