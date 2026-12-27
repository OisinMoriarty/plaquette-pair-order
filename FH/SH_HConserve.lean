/-
  The discrete physical field obeys every required oriented local balance equation.
-/
import FH.SH_HInside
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


def sources (H : Observer) : Sheet :=
  fun fl p => srcAt H fl (xy p) (hat p.2.2)

theorem oriented (H : Observer) (o : Fin 3) (fl : FreeList) (p : Pos) :
    (field H o).src fl p =
      diff Z (soft H 2) fl (rot o p) +
      diff X (soft H 0) fl (rot o p) + diff Y (soft H 1) fl (rot o p) := by
  have e (o : Fin 3) (f : Sheet) (x : Pos) :
      diff x (turn o f) fl p = diff (rot o x) f fl (rot o p) := by
    simp only [diff_eval,Pi.sub_apply,slide_apply,turn,rot_add]
  simp only [Field.src,field,Pi.add_apply,e]
  fin_cases o
  · exact (add_comm (_ + _) _).trans (add_assoc _ _ _).symm
  · exact (congrArg (· + diff Z (soft H 2) fl (rot 1 p))
      (add_comm (diff Y (soft H 1) fl (rot 1 p)) (diff X (soft H 0) fl (rot 1 p)))).trans
      ((add_comm (_ + _) _).trans (add_assoc _ _ _).symm)
  · exact add_right_comm _ _ _

theorem conserve (hg : GraphOk H.Q H.G) (hw : Unrestricted 16 H.Q H.lam)
    (hf : good H fl) (hv : validPath H fl) (hi : Interior H.Q (rot o p)) :
    (field H o).src fl p = turn o (sources H) fl p := by
  rw [oriented,hi.vertical_diff hv]
  simp only [diff_eval,Pi.sub_apply,slide_apply,soft_eq (by decide : (0:Fin 3) ≠ 2),
    soft_eq (by decide : (1:Fin 3) ≠ 2)]
  simpa [X,Y,xy,nbr,turn,sources] using balance hg hw hf hi.hatInner

structure Honest (μ : Mean) (H : Observer) : Prop where
  graph : GraphOk H.Q H.G
  wall : Unrestricted 16 H.Q H.lam
  moves : ∀ fl, μ.live fl → good H fl
  path : ∀ fl, μ.live fl → validPath H fl

structure Pure (μ : Mean) (H : Observer) : Prop extends Honest μ H where
  empty : H.G = Graph.empty
  none : ∀ fl, μ.live fl → ∀ i, (fl.2.2 i).isPin = false

def Margin (Q : Box) (S : Finset Pos) (o : Fin 3) (n a b : ℕ) :=
  ∀ p ∈ S, ∀ i, i < n → ∀ j, j < a+2*n → ∀ k, k < b+2*n →
    Interior Q (rot o (p+at3 i j k))

theorem Honest.local_eq (h : Honest μ H) (hi : Margin H.Q S o n a b) :
    Local μ S (field H o) (turn o (sources H)) n a b := by
  intro fl hl p hp i hi' j hj k hk
  exact conserve h.graph h.wall (h.moves _ hl) (h.path _ hl) (hi p hp i hi' j hj k hk)

theorem Pure.local_eq (h : Pure μ H) (hi : Margin H.Q S o n a b) :
    Local μ S (field H o) 0 n a b := by
  intro fl hl p hp i hi' j hj k hk
  rw [h.toHonest.local_eq hi fl hl p hp i hi' j hj k hk]
  exact src_empty h.empty (h.none _ hl) _ _

#print axioms Honest.local_eq
#print axioms Pure.local_eq
end FH.QG.SH.MF.Tr
