/-
  Disjoint subfields evaluated at lattice sites. The time convention includes the lower endpoint of each subfield.
-/
import FH.SH_YLocal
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

def point (x : Site) (t : ℝ) : V3 := (x.1,x.2,t)

@[simp] theorem project_point (x : Site) (t : ℝ) : project (point x t) = x := by
  ext <;> simp only [project,point,Int.floor_eq_iff] <;> constructor <;> linarith

@[simp] theorem point_in (x : Site) (t : ℝ) :
    point x t ∈ region Q ↔ x ∈ Q.sites ∧ Q.t0 ≤ t ∧ t < Q.t1 := by
  rw [region_iff,project_point];rfl

open Classical in
def step (Q : Box) (b : Vec) (x : Site) (t : ℝ) : Vec :=
  if point x t ∈ region Q then b else 0

theorem step_meas (Q : Box) (b : Vec) (x : Site) (i : Fin 3) :
    Measurable fun t => step Q b x t i := by
  classical
  have hh : Measurable (point x) := by unfold point; fun_prop
  simp only [step,ite_apply]
  exact Measurable.ite (hh (region_meas Q)) measurable_const measurable_const

theorem step_le (Q : Box) (b : Vec) (x : Site) (t : ℝ) (i : Fin 3) :
    |step Q b x t i| ≤ |b i| := by
  unfold step
  split_ifs <;> simp

namespace Boxes
variable (t : Boxes ι)

def val (x : Site) (s : ℝ) := t.b + ∑ i ∈ t.I, step (t.R i) (t.z i) x s

theorem val_out (x : Site) (s : ℝ) (h : ∀ i ∈ t.I, point x s ∉ region (t.R i)) :
    t.val x s = t.b := by
  unfold val
  rw [Finset.sum_eq_zero ?_,add_zero]
  exact fun i hi => if_neg (h i hi)

theorem val_in (x : Site) (s : ℝ) {i : ι} (hi : i ∈ t.I) (h : point x s ∈ region (t.R i)) :
    t.val x s = t.b + t.z i := by
  classical
  unfold val
  rw [Finset.sum_eq_single_of_mem i hi ?_,step,if_pos h]
  exact fun j hj hne => if_neg fun he => Set.disjoint_left.mp (t.sep hj hi hne) he h

theorem val_unit : UnitField t.val := by
  classical
  constructor
  · intro x s
    by_cases h : ∃ i ∈ t.I, point x s ∈ region (t.R i)
    · obtain ⟨i,hi,hh⟩ := h
      rw [t.val_in x s hi hh];exact t.unit i hi
    · push Not at h
      rw [t.val_out x s h];exact t.small
  · intro x i
    simp only [val,Pi.add_apply,Finset.sum_apply]
    exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ => step_meas _ _ _ _)

theorem fits (P : Params) (G : Graph) : t.Fits P (currentField P G t.val) := by
  constructor
  · intro Q h
    refine EqualOn.flat (fun x hx s hl hu => t.val_out x s fun i hi hh =>
      Set.disjoint_left.mp (h i hi) ((point_in x s).2 ⟨hx,hl.le,hu⟩) hh) P G
  · intro i hi Q h
    refine EqualOn.flat (fun x hx s hl hu => t.val_in x s hi
      (h ((point_in x s).2 ⟨hx,hl.le,hu⟩))) P G

end Boxes

#print axioms Boxes.fits
#print axioms Boxes.val_unit
end FH.QG.SH.MF
