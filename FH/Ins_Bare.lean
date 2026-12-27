/-
FH.Ins_Bare. The ungraded pressure estimate pays the same price at D ≤ exp(Λ²).
-/
import FH.Ins_Regime
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.T FH.F8 FH.QG.SH
variable {X : FHG.Fix3} {Cs ps B C Cb C₀ K β γ : ℝ} {c : Case} {w : Wit}

theorem coarse (h : MF.Setup rk X Cs ps c Cb C₀ K (3/4*c.D))
    (d : 512 ≤ c.D) (u : c.D ≤ Real.exp (c.Λ^2)) (large : Large w.Q (3/4*c.D)) :
    F4.bE c.P Cb C₀ c.g w.b w.Q ≤ cost c w (MF.quad X Cb C₀ K) (MF.trim X C₀ K) := by
  have z : 1 ≤ 3/4*c.D := by linarith
  have y : 0 < 3/4*c.D := zero_lt_one.trans_le z
  have r : 3/4*c.D*(c.P.ε₀+c.g) ≤ 256+K := by
    rw [mul_add]
    exact add_le_add (eps h.prior u) h.pins
  have q : Cb ≤ MF.quad X Cb C₀ K :=
    (le_max_left Cb X.X.C₁).trans (le_add_of_nonneg_right (mul_nonneg zero_le_two (MF.rateC_nn h.ok h.c0 h.k1)))
  have t : FH.F8.budget X C₀ K ≤ MF.trim X C₀ K := by
    have a := FH.F8.budget_pos h.c0 h.k1 X
    have b := MF.toll_nn X.X.P₀
    have e := remC_nn (show 0 < X.σ from h.ok.x.g11.1) a.le b
    unfold MF.trim MF.rateC plainC
    linarith only [a,b,e]
  have p := MF.bare_numeric h.c0 h.k1 h.ok q r z large w.b
  refine p.trans ?_
  have v : 0 ≤ w.Q.vol := by unfold Box.vol;have := w.Q.hlen;positivity
  unfold dens main cost
  rw [show FH.n3 w.b = FHG.n3 w.b from rfl,show c.P.σ = X.σ from h.same.2.2.1,wt y]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (show 0 ≤ (3/4*c.D)^X.σ/(3/4*c.D) by positivity)) v]
#print axioms coarse
end FH.Ins
