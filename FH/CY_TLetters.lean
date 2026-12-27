/-
Exact displacement grading for all non-source letters, with the actual hop lists and their signs.
-/
import FH.CY_TPair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.P FH.R6 Matrix
open scoped Matrix
variable {D₀ : Local} {s : FHG.Shape} {X Y : Finset s.V}
  {A B : M1 s} {U V : M2 s} {L : s.V → ℝ} {x y z : ℝ}
  {v : Fin 3 → ℝ}

def disp (v : Fin 3 → ℝ) (l : Lt s) := v 0 * l.dsp true + v 1 * l.dsp false

set_option maxHeartbeats 1400000 in
theorem letter_move (hD : D₀.Good) (ε : ℝ) (hor : Bool)
    (l : Lt s) (h : l.src = 0) (k : Gate s L v (l.X D₀)) :
    Shift (doubled (s:=s) L) (disp v l) (l.mat D₀ ε hor) := by
  have q := fun X => site (s:=s) (L:=L) (QX_sc hD X)
  rcases l with a | p | e | p | p | p | p | p
  · have eq : disp v (.inl a) = walk v [a] := (walk_split v [a]).symm
    rw [eq,show walk v [a] = turn v a by simp [walk]]
    exact (((Wh_move a k).left (q _)).right (q _)).dbl.coeff _
  · have eq : disp v (.inr (.inl p)) = walk v [p.1,p.2] :=
      (walk_split v [p.1,p.2]).symm
    rw [eq,show walk v [p.1,p.2] = turn v p.1 + turn v p.2 by simp [walk]]
    exact (((A2_move hD p.1 p.2 k).left (q _)).right (q _)).dbl.coeff _
  · have eq : disp v (.inr (.inr (.inl e))) = 0 := by simp [disp,Lt.dsp,Lt.hops]
    rw [eq]
    have f := fun a => site (s:=s) (L:=L) (qq_sc a)
    exact ((((Shift.one.coeff _).add (((f _).add (f _)).coeff _)).left (q _)).right
      (q _)).dbl.coeff _
  · have eq : disp v (.inr (.inr (.inr (.inl p)))) = jump v p := by
      cases r : p.1.1.2 <;> cases r' : p.2 <;> simp [disp,jump,axis,Lt.dsp,r,r']
    rw [eq]
    have b := bond hD p k
    have a := site (s:=s) (L:=L) (PX_sc hD (Xe s p.1))
    exact ((b.first.right (Shift.one.sub a.second)).add
      (b.second.right (Shift.one.sub a.first))).coeff _
  · have eq : disp v (.inr (.inr (.inr (.inr (.inl p))))) = jump v p := by
      cases r : p.1.1.2 <;> cases r' : p.2 <;> simp [disp,jump,axis,Lt.dsp,r,r']
    rw [eq,Lt.mat]
    split
    · exact ((cross hD p k).left (project hD _)).right (project hD _)
    exact .zero
  · simp [Lt.src] at h
    split at h <;> norm_num at h
  · have eq : disp v (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) =
        walk v (p.1 :: p.2.1 ++ pairs p.2.2) :=
      (walk_split v (p.1 :: p.2.1 ++ pairs p.2.2)).symm
    rw [eq,Lt.mat]
    split
    · exact (first_move hD p.1 p.2.1 p.2.2 k).dbl.coeff _
    exact .zero
  · have eq : disp v (.inr (.inr (.inr (.inr (.inr (.inr (.inr p))))))) =
        walk v (p.1.1 :: p.1.2 :: pairs p.2) :=
      (walk_split v (p.1.1 :: p.1.2 :: pairs p.2)).symm
    rw [eq,Lt.mat]
    split
    · exact .zero
    exact (second_move hD p.1 p.2 k).dbl.coeff _

#print axioms letter_move
end FH.CY
