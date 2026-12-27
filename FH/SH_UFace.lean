/-
  A single signed face convention for all three orientations, with uniform domination over continuous time shifts.
-/
import FH.SH_URim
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

def face (H : Observer) (o : Fin 3) (s t : ℝ) (a b : ℕ) :=
  if o = 2 then plate a b (turn 2 (level H s)) else side H o s t a b

def fringe (H : Observer) (o : Fin 3) (a b : ℕ) :=
  if o = 2 then rimCost H a b else sideCost H o a b

theorem Pure.bound (h : Pure μ H) (hl : μ.live fl) (hi : Margin H.Q S o n a b)
    (hn : 0 < n) (hp : p ∈ S) (hs : 0 ≤ s) (hs' : s < 2) (ht : 0 ≤ t) (ht' : t < 2) :
    |face H o s t a b fl p - plate a b (field H o).nx fl p| ≤ fringe H o a b fl p := by
  rw [face,fringe]
  split_ifs with ho
  · subst o
    have he : plate a b (turn 2 (level H s) - turn 2 (soft H 2)) fl p =
        plate a b (-turn 2 (adjacentFlow H s)) fl p :=
      plate_at (fun _ hj _ hk => h.level_eq hl (apex hi hn hp hj hk) hs hs')
    simp only [plate,map_sub,map_neg,Pi.sub_apply,Pi.neg_apply] at he
    change |plate a b (turn 2 (level H s)) fl p - plate a b (turn 2 (soft H 2)) fl p| ≤ _
    rw [plate,plate,he,abs_neg]
    exact rim_err H hs hs' a b fl p
  · exact side_err ho H hs hs' ht ht' a b fl p

theorem fringe_tv (h : Honest μ H) (hm : Paid μ (massBound H) M) (o : Fin 3) (R : Patch) :
    Variation μ (fringe H o R.a R.b) (12*R.r*M) := by
  intro S
  have h₁ := mul_le_mul_of_nonneg_right R.left hm.nn
  have h₂ := mul_le_mul_of_nonneg_right R.right hm.nn
  rw [fringe]
  split
  · exact (rim_tv h hm _ _ S).cost (by linarith)
  · exact (side_tv h hm _ _ _ S).cost (by linarith [mul_nonneg R.pos.le hm.nn])

#print axioms Pure.bound
#print axioms fringe_tv
end FH.QG.SH.MF.Tr
