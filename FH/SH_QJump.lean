/-
  The horizontal jump at the positive end of a bond, for both an event and the midpoint of a graph edge.
-/
import FH.SH_QTime
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}


structure Jump where
  site : Site
  t : ℝ
  w : ℝ

def move (o : Fin 3) (y : FH.HX.Cu.Ev) : Jump :=
  ⟨anchor y.2,y.1,BR.mvE (axis o) y.2⟩

def hop (o : Fin 3) (G : Graph) (e : Fin G.E) : Jump :=
  let E := G.edge e
  let v := G.node E.tl
  let d := G.node E.hd
  ⟨upperEnd v.site d.site,mid v d,displacement G (axis o) e⟩

open Classical in
def active (H : Observer) : Finset (Fin H.G.E) := Finset.univ.filter (Full H.Q H.G)

def stock (H : Observer) (o : Fin 3) (fl : FreeList) (u : Jump → ℝ) :=
  (∑ i, u (move o (fl.2.1 i,fl.2.2 i))) + ∑ e ∈ active H, u (hop o H.G e)

namespace Jump

def cell (j : Jump) : Pos := (j.site.1,j.site.2,⌊j.t⌋)

def atCell (j : Jump) (p : Pos) := if j.cell = p then j.w else 0

def fraction (j : Jump) := j.t - ⌊j.t⌋

theorem frac_nn (j : Jump) : 0 ≤ j.fraction := sub_nonneg.mpr (Int.floor_le _)
theorem frac_le (j : Jump) : j.fraction ≤ 1 := by
  unfold fraction;linarith [Int.lt_floor_add_one j.t]

end Jump

open FH.HX.Cu

theorem step_atom (p : Pos) (b : Vec) (x : Site) (t : ℝ) :
    step (atom p) b x t = if (x.1,x.2,⌊t⌋) = p then b else 0 := by
  simp only [step,atom_iff,slot,project_point]
  rfl

theorem atom_move (o : Fin 3) (p : Pos) (y : Ev) :
    horizontal (step (atom p) (axis o)) y = (move o y).atCell p := by
  rw [horizontal,step_atom,Jump.atCell]
  simp only [move,Jump.cell]
  split
  · rfl
  · cases y.2 <;> simp [BR.mvE]

theorem atom_z (ho : o ≠ 2) (p : Pos) (x : Site) (t : ℝ) : step (atom p) (axis o) x t 2 = 0 := by
  rw [step_atom]
  split <;> simp [axis,ho]

theorem atom_edge (ho : o ≠ 2) (p : Pos) (G : Graph) (e : Fin G.E) :
    flow (step (atom p) (axis o)) G e = (hop o G e).atCell p := by
  simp only [flow,edgeFlow,edgeWire,atom_z ho,intervalIntegral.integral_zero,step_atom,
    Jump.atCell,Jump.cell,hop,displacement]
  have hu : axis o 2 = 0 := if_neg ho
  split <;> simp [hu]

#print axioms atom_edge
#print axioms atom_move
end FH.QG.SH.MF.Tr
