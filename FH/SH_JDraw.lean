/-
  Integrate a finite set of point costs against the genuine phase and translation law.
-/
import FH.SH_JHit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}

namespace Patch
variable {I : Finset Pos} {L : Pos → ℝ≥0∞}

def majorant (B : Patch) (I : Finset Pos) (L : Pos → ℝ≥0∞) (V : Box) :=
  ∑ p ∈ I, B.point p V * L p

theorem self_le (h : B.index V ∈ I) (L : Pos → ℝ≥0∞) :
    L (B.index V) ≤ B.majorant I L V := by
  have e := Finset.single_le_sum (f:=fun p => B.point p V * L p) (fun _ _ => bot_le) h
  simp only [point_self,one_mul] at e
  exact e

theorem measurable (B : Patch) (I : Finset Pos) (L : Pos → ℝ≥0∞) (Q : Box)
    (k cp : ℕ) (x : Site) (i : Draw Q.s k cp) :
    Measurable fun θ => B.majorant I L (plot Q k cp x i θ) :=
  Finset.measurable_sum _ fun p _ => (point_meas B Q p k cp x i).mul measurable_const

theorem draw (B : Patch) (h : Room Q.s k cp) (x : Site) (I : Finset Pos) (L : Pos → ℝ≥0∞) :
    (∑ i : Draw Q.s k cp, ∫⁻ θ in phases, B.majorant I L (plot Q k cp x i θ)) ≤
      Fintype.card (Draw Q.s k cp) * er (major k cp / Q.s^3) * ∑ p ∈ I, L p := by
  have he (i : Draw Q.s k cp) :
      (∫⁻ θ in phases, B.majorant I L (plot Q k cp x i θ)) =
        ∑ p ∈ I, (∫⁻ θ in phases, B.point p (plot Q k cp x i θ)) * L p := by
    unfold majorant
    rw [lintegral_finset_sum _ (fun p _ => (point_meas B Q p k cp x i).mul measurable_const)]
    exact Finset.sum_congr rfl fun p _ => lintegral_mul_const _ (point_meas B Q p k cp x i)
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_right' (point_est _ _ h _) _

theorem draw_cost (B : Patch) (h : Room Q.s k cp) (x : Site) (hs : 0 < Q.s)
    (hl : ∑ p ∈ I, L p ≤ er (C*Q.s^3)) :
    (∑ i : Draw Q.s k cp, ∫⁻ θ in phases, B.majorant I L (plot Q k cp x i θ)) ≤
      Fintype.card (Draw Q.s k cp) * er (major k cp * C) := by
  refine ((B.draw h x I L).trans (mul_le_mul_left' hl _)).trans_eq ?_
  rw [mul_assoc,← ENNReal.ofReal_mul (div_nonneg h.major_pos.le (by positivity))]
  congr 2
  field_simp
end Patch

#print axioms Patch.draw_cost
#print axioms Patch.measurable
end FH.QG.SH.Avg
