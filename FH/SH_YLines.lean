/-
  Linearity of the edge currents over the subfields, including crossings at a time boundary.
-/
import FH.SH_YBoxes
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

theorem step_int (Q : Box) (b : Vec) (x : Site) (i : Fin 3) (s t : ℝ) :
    IntervalIntegrable (fun u => step Q b x u i) volume s t :=
  (intervalIntegrable_const (a:=s) (b:=t) (μ:=volume) (c:=b i)).mono_fun
    (step_meas _ _ _ _).aestronglyMeasurable (Eventually.of_forall fun u => by
      simpa only [Real.norm_eq_abs] using step_le Q b x u i)

namespace Boxes
variable (t : Boxes ι)

def part (i : ι) : Subfield := step (t.R i) (t.z i)

theorem val_apply (x : Site) (s : ℝ) (j : Fin 3) :
    t.val x s j = t.b j + ∑ i ∈ t.I, t.part i x s j := by
  simp only [val,part,Pi.add_apply,Finset.sum_apply]

theorem line (x : Site) (s u : ℝ) :
    (∫ y in s..u, t.val x y 2) =
      (u-s) * t.b 2 + ∑ i ∈ t.I, ∫ y in s..u, t.part i x y 2 := by
  have hh : ∀ i ∈ t.I, IntervalIntegrable (fun y => t.part i x y 2) volume s u :=
    fun i _ => step_int _ _ _ _ _ _
  have hh' : IntervalIntegrable (fun y => ∑ i ∈ t.I, t.part i x y 2) volume s u := by
    convert IntervalIntegrable.sum _ hh using 1
    ext y; simp only [Finset.sum_apply]
  simp only [t.val_apply]
  rw [intervalIntegral.integral_add intervalIntegrable_const hh',
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_finset_sum hh]

theorem wire (v d : Node) :
    edgeWire t.val v d = (d.time-v.time)*t.b 2 + ∑ i ∈ t.I, edgeWire (t.part i) v d := by
  unfold edgeWire
  rw [t.line,t.line,Finset.sum_add_distrib]
  ring

theorem edge (G : Graph) (e : Fin G.E) :
    flow t.val G e = displacement G t.b e + ∑ i ∈ t.I, flow (t.part i) G e := by
  unfold displacement flow edgeFlow
  dsimp only
  rw [t.val_apply,t.val_apply,t.wire]
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem edges (Q : Box) (G : Graph) :
    aggregate Q G (flow t.val G) - edgeX Q 1 G (fun _ => t.b) =
      ∑ i ∈ t.I, aggregate Q G (flow (t.part i) G) := by
  classical
  change aggregate Q G (flow t.val G) - aggregate Q G (displacement G t.b) = _
  unfold aggregate
  rw [← Finset.sum_sub_distrib, Finset.sum_comm (s:=t.I)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Full Q G e
  · simp only [if_pos h,t.edge,add_sub_cancel_left]
  · simp [h]

end Boxes

#print axioms Boxes.edges
end FH.QG.SH.MF
