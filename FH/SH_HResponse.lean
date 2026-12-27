/-
  The summed site response includes vertical transport on both halves of every full edge.
-/
import FH.SH_HVertical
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

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

def wireVal (x : Site) (κ : ℝ → ℝ) (v d : Node) :=
  mark v.site x * (κ v.time - κ (mid v d)) + mark d.site x * (κ (mid v d) - κ d.time)

def stem (x : Site) (κ : ℝ → ℝ) (G : Graph) (e : Fin G.E) :=
  let E := G.edge e
  (E.ne:ℝ) * wireVal x κ (G.node E.tl) (G.node E.hd)

def response (H : Observer) (fl : FreeList) (x : Site) (κ : ℝ → ℝ) :=
  record x κ (logbook (H.hist fl)) + ∑ e ∈ active H, stem x κ H.G e

theorem response_sub (H : Observer) (fl : FreeList) (x : Site) (κ ψ : ℝ → ℝ) :
    response H fl x κ - response H fl x ψ = response H fl x (fun t => κ t - ψ t) := by
  unfold response
  rw [add_sub_add_comm,record_sub,←Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  simp only [stem,wireVal]
  ring

theorem atom_stem (x : Site) (k : ℤ) (G : Graph) (e : Fin G.E) :
    flow (step (atom (clock x k)) (axis 2)) G e = stem x (ramp k) G e := by
  simp only [flow,edgeFlow,stem,edgeWire,wireVal,step_space _ _ _ (by decide : (0:Fin 3) ≠ 2),
    step_space _ _ _ (by decide : (1:Fin 3) ≠ 2),step_time,mul_zero,zero_add,
    intervalIntegral.integral_const_mul,int_window]

theorem atom_move_zero (p : Pos) (y : Ev) :
    horizontal (step (atom p) (axis 2)) y = 0 := by
  rw [atom_move,Jump.atCell]
  rcases y with ⟨t,e⟩
  cases e <;> simp [move,BR.mvE,axis]

theorem hard_z (h : validPath H fl) {x : Site} {k : ℤ}
    (hx : x ∈ H.Q.sites) (hl : H.Q.t0 ≤ k) (hu : (k:ℝ)+1 ≤ H.Q.t1) :
    hard H 2 fl (clock x k) = beginAt H x + response H fl x (ramp k) := by
  classical
  simp only [hard,Observer.J,reading,current,lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    atom_move_zero,Finset.sum_const_zero,add_zero]
  change aggregate H.Q H.G _ + vertical H.P _ H.Q H.lam.wlo (logbook (H.hist fl)) = _
  rw [atom_vert h hx hl hu]
  simp only [response,active,Finset.sum_filter,aggregate,atom_stem,Observer.hist]
  ring

#print axioms hard_z
#print axioms response_sub
end FH.QG.SH.MF.Tr
