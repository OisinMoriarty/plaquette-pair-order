/-
  Linearity of the centered volume and jump currents over a disjoint family of boxes.
-/
import FH.SH_YLines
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

theorem step_total_int (P : Params) (a : Word) (l : List Timed) (Q R : Box) (b : Vec) :
    IntegrableOn (totalWire P (step R b) Q.sites a l) (Set.Ioo Q.t0 Q.t1) := by
  have hm : Measurable (totalWire P (step R b) Q.sites a l) := by
    unfold totalWire wire
    refine Finset.measurable_sum _ fun z _ => (step_meas _ _ _ _).mul (Measurable.sub ?_ measurable_const)
    simpa [count] using word_meas a l {z}
  refine Measure.integrableOn_of_bounded (by simp) hm.aestronglyMeasurable
    (M:=Q.sites.card * (|b 2| * (2 + |P.ν|))) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,totalWire,← nsmul_eq_mul,← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [wire,abs_mul]
  refine mul_le_mul (step_le _ _ _ _ _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
    (abs_nonneg _) (abs_nonneg _)
  cases wordAt a l t x <;> norm_num [Letter.n]

namespace Boxes
variable (t : Boxes ι)

theorem constant_unit : UnitField (fun _ _ => t.b) :=
  ⟨fun _ _ => t.small,fun _ _ => measurable_const⟩

theorem vert_diff (P : Params) (Q : Box) (a : Word) (l : List Timed) :
    vertical P t.val Q a l - t.b 2 * (occupation Q a l - P.ν*Q.vol) =
      ∑ i ∈ t.I, vertical P (t.part i) Q a l := by
  have eh : EqualOn (fun _ _ => t.b) Q t.b := fun _ _ _ _ _ => rfl
  rw [← eh.vert P a l]
  simp only [vertical_set]
  rw [← integral_sub (t.val_unit.total_int _ _ _ _ _ _) (t.constant_unit.total_int _ _ _ _ _ _),
    ← integral_finset_sum t.I (f:=fun i => totalWire P (t.part i) Q.sites a l)
      (fun i _ => step_total_int P a l Q (t.R i) (t.z i))]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  dsimp only
  unfold totalWire MF.wire
  rw [← Finset.sum_sub_distrib, Finset.sum_comm (s:=t.I)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [t.val_apply,← Finset.sum_mul]
  ring

theorem hor_diff (y : Ev) : horizontal t.val y - mvE t.b y.2 =
    ∑ i ∈ t.I, horizontal (t.part i) y := by
  rcases y with ⟨u,e⟩
  cases e with
  | pin => simp [horizontal,mvE]
  | move x o l₁ l₂ l₃ l₄ =>
    cases o <;> simp only [horizontal,mvE,Bool.false_eq_true,if_false,if_true,t.val_apply,
      add_mul,add_sub_cancel_left,Finset.sum_mul]

theorem jumps (ℓ : List Ev) :
    (ℓ.map fun y => horizontal t.val y - mvE t.b y.2).sum =
      ∑ i ∈ t.I, (ℓ.map (horizontal (t.part i))).sum := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    rw [ih,t.hor_diff]

end Boxes

#print axioms Boxes.vert_diff
#print axioms Boxes.jumps
end FH.QG.SH.MF
