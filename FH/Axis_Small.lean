/-
Finiteness of every nonempty initial coefficient mass. The only
threshold needed is an Rmin chosen after the fixed constants and
before R₀, as allowed in 0.5. The proof also covers negative κ.
-/
import FH.Axis_Common
import FH.R6_Pref
import FH.R6_GZ
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.R6
open FH.PB hiding stB prefB prefTB mkS mrX valB
open FHG hiding Fld C17
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)

theorem cost_mono (ε : ℝ) (P : Params) (a : Bool) (d J : ℕ)
    {κ κ' : ℝ} (hle : κ ≤ κ') (Z : Finset (Sl d × Fin J)) :
    GZ b ε P a d J κ Z ≤ GZ b ε P a d J κ' Z := by
  apply lintegral_mono
  intro θ
  apply ENNReal.ofReal_le_ofReal
  unfold AR.tilt
  apply Real.exp_le_exp.mpr
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right hle
  unfold kZ
  have hT := Tfail_nonneg (Y := Ysy b ε a d) (β:=J*1) (by positivity) θ
  exact add_nonneg ((show (0:ℝ) ≤ 18 * ((dtot θ:ℝ) + Tfail (J * 1) θ / 1) by
    positivity).trans (Int.le_ceil _)) (Nat.cast_nonneg _)

def Ready : Prop := ∀ a d J, Even d → 4 ≤ d → NeZero d → NeZero J →
  FinCost b q.ε (Pm' D F q μ m) a d J (cq cst F q).κ

theorem eventually_ready (hD : D.Good) (ht : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ : ℝ, |μ| ≤ 1 →
      ∀ m : ℝ, Ready b cst F q μ m := by
  obtain ⟨C,hC,h⟩ := GZ_exp hD b
  let w := fun k : ℝ => C * Real.exp (-(6 * 0 + 66 * max k 0)) / (1 + D.τ)
  have t0 := hD.τpos
  have hw : ∀ k, 0 < w k := fun k => by unfold w; positivity
  refine ⟨⟨0,fun f l r e => - Real.log (w (cst F f l r e).κ),1,one_pos⟩,?_⟩
  intro q hq μ hμ m a d J ed hd nd nJ Z hz
  let k := (cq cst F q).κ
  let P := Pm' D F q μ m
  have hr : - Real.log (w k) ≤ q.R₀ := hq.R.2
  have he : q.ε ≤ w k := by
    refine hq.e.2.2.1.trans ?_
    rw [← Real.exp_log (hw k)]
    exact Real.exp_le_exp.mpr (neg_le.mp hr)
  have hp : |P.τ * P.μ| ≤ D.τ := by
    change |F.X.P₀.τ * μ| ≤ D.τ
    rw [ht,abs_mul,abs_of_pos t0]
    exact mul_le_of_le_one_right t0.le hμ
  have hb := h (max k 0) 0 D.τ (le_max_right _ _) le_rfl t0.le q.ε hq.e.1 he
    P hp a d J ed hd Z hz
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((cost_mono b q.ε P a d J (le_max_left k 0) Z).trans hb)
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.eventually_ready
