/-
Integrated two-sided comparison to FHG.Zper on the actual torus.
-/
import FH.P84A_ClosePoint
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

variable {B : ℝ}

theorem shut (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (hB : 22 ≤ B) (P : Params)
    (hu : 1 ≤ u) :
    er (Real.exp (-(B*d^2))) * (∑ i, W P Φ d u i i) ≤ FHG.Zper P 0 Fld.zero Φ d u := by
  rw [Zper_eq hu,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [W_eq,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (Sx_meas _ _ _) fun ts hs =>
    (close_point hd hu hs hΦ hB P i ev).1

theorem opn (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (hB : 22 ≤ B) (P : Params)
    (hu : 1 ≤ u) :
    FHG.Zper P 0 Fld.zero Φ d u ≤ er (Real.exp (B*d^2)) * (∑ i, W P Φ d u i i) := by
  rw [Zper_eq hu,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [W_eq,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' (Sx_meas _ _ _) fun ts hs =>
    (close_point hd hu hs hΦ hB P i ev).2

#print axioms shut
#print axioms opn
end FH.P84A
