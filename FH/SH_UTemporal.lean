/-
  A temporal cross section uses the actual post-action word and the exact contribution of the two vertical parts of each edge.
-/
import FH.SH_ULateral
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

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

def moment (s : ℝ) (p : Pos) := (p.2.2:ℝ) + s

def level (H : Observer) (s : ℝ) : Sheet := fun fl p =>
  ((H.hist fl).word (moment s p) (xy p)).n - H.P.ν +
    ∑ e ∈ active H, stem (xy p) (past (moment s p)) H.G e

def delay (s : ℝ) (p : Pos) := pulse true (moment s p) p.2.2

def lateSrc (H : Observer) (s : ℝ) : Sheet := fun fl p =>
  srcAt H fl (xy p) (delay s p)

def adjacentFlow (H : Observer) (s : ℝ) : Sheet :=
  diff X (delta true s H 0) + diff Y (delta true s H 1)

theorem level_diff (hv : validPath H fl) (hi : Interior H.Q p) (s : ℝ) :
    level H s fl p - soft H 2 fl p = response H fl (xy p) (delay s p) := by
  rw [level,record_eq hv,hi.vertical hv,add_assoc]
  change beginAt H _ + response H fl _ _ - _ = _
  rw [add_sub_add_left_eq_sub,response_sub]
  rfl

theorem adjacentFlow_eq (H : Observer) (s : ℝ) (fl : FreeList) (p : Pos) :
    adjacentFlow H s fl p =
      (carry H 0 fl (delay s p) (nbr (xy p) true) - carry H 0 fl (delay s p) (xy p)) +
      (carry H 1 fl (delay s p) (nbr (xy p) false) - carry H 1 fl (delay s p) (xy p)) := by
  simp [adjacentFlow,diff_eval,slide_apply,delta_eq,delay,moment,X,Y,xy,nbr]

theorem level_eq (h : Honest μ H) (hl : μ.live fl) (hi : Interior H.Q p)
    (hs : 0 ≤ s) (hu : s < 2) :
    level H s fl p - soft H 2 fl p =
      lateSrc H s fl p - adjacentFlow H s fl p := by
  have hd : Band p.2.2 (delay s p) := pulse_band _ (by unfold moment;linarith)
    (by unfold moment;linarith)
  have he := balance h.graph h.wall (h.moves _ hl) (hd.inner hi)
  rw [level_diff (h.path _ hl) hi,adjacentFlow_eq,lateSrc]
  linarith

theorem Pure.level_eq (h : Pure μ H) (hl : μ.live fl) (hi : Interior H.Q p)
    (hs : 0 ≤ s) (hu : s < 2) :
    level H s fl p - soft H 2 fl p = -adjacentFlow H s fl p := by
  rw [Tr.level_eq h.toHonest hl hi hs hu,lateSrc,src_empty h.empty (h.none _ hl),zero_sub]

#print axioms level_eq
#print axioms Pure.level_eq
end FH.QG.SH.MF.Tr
