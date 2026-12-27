/-
Exact temporal comparison in both directions for a fixed path and its two parts.
-/
import FH.DT_TimeSeam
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

namespace Temporal
open Classical FH.F4 FH.BR Transfer
variable {Q : Box} {a b c s t r : ℝ} {G H : Integrand} {P : Params} {Φ : FHG.MPot}
variable {L L₁ L₂ : List Ev} {u v w : Word} {π l l' : List Timed}
variable {R : Finset Site} {x y z : XR Q.sites}


theorem factor_cut (P : Params) (p : ∀ q ∈ L, q.1 ≠ s) :
    factor P L = factor P (early s L) * factor P (late s L) := by
  have u : L.filter (fun q => !decide (q.1 < s)) = late s L := by
    refine List.filter_congr fun q hq => ?_
    rcases lt_or_gt_of_ne (p q hq) with h|h <;> simp [h,not_lt.2 h.le]
  have k := List.filter_append_perm (fun q : Ev => decide (q.1 < s)) L
  rw [u] at k
  exact ((k.map (ampL P 0 0)).prod_eq.symm).trans
    (by rw [List.map_append,List.prod_append]; rfl)

theorem Exact.prices (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (p : Exact Q.sites π L s x z y) :
    |exponent P Φ Q (exw Q.sites x) (order π L) -
      (exponent P Φ (first Q hs) (exw Q.sites x) (lo π L s) +
        exponent P Φ (last Q hs) (exw Q.sites z) (hi π L s))| ≤ cost hs P.ε₀ := by
  have u := p.path.occupation_sum hs
  have v := p.path.potential_sum hs hΦ
  have e : order π L = lo π L s ++ hi π L s := order_cut p.pres p.avoid
  unfold exponent
  rw [e,u]
  refine le_trans (le_of_eq ?_) v
  congr 1
  ring

theorem together (hs : Interior Q s) (hΦ : FHGR.U.PotOkM P.ε₀ Φ)
    (p : Exact Q.sites π L s x z y) :
    density P Φ Q π L x y ≤ er (Real.exp (cost hs P.ε₀)) * pair P Φ Q π L hs x z y ∧
    pair P Φ Q π L hs x z y ≤ er (Real.exp (cost hs P.ε₀)) * density P Φ Q π L x y := by
  have m : run (order π L) (exw Q.sites x) = some (exw Q.sites y) := by
    change run (order π L) _ = _
    rw [show order π L = lo π L s ++ hi π L s from order_cut p.pres p.avoid,
      FH.Fin.run_append,p.path.first_run]
    exact p.path.last_run
  have e : pair P Φ Q π L hs x z y =
      er (factor P L) * er (Real.exp (exponent P Φ (first Q hs) (exw Q.sites x) (lo π L s) +
        exponent P Φ (last Q hs) (exw Q.sites z) (hi π L s))) := by
    unfold pair
    rw [value (Q:=first Q hs) (p.good.lo s) p.path.first_run,
        value (Q:=last Q hs) (p.good.hi s) p.path.last_run, factor_cut P p.avoid,
        ENNReal.ofReal_mul (factor_nn _ _),Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
    unfold lo hi
    ac_rfl
  have u := abs_le.1 (p.prices hs hΦ)
  rw [e,value p.good m]
  constructor <;> rw [mul_left_comm (er (Real.exp _)) (er (factor _ _)),← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add] <;>
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))) _

end Temporal
end FH.DT
#print axioms FH.DT.Temporal.together

