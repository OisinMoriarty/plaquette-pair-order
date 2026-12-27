/-
The exact site-basis sign of translating any letter across the spatial seam.
-/
import FH.CY_ZSite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC Matrix
open scoped Kronecker
variable {s : FHG.Shape} {e : s.V ≃ s.V}
    {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {r : Route s s}
    {A B : M2 s} {l : Lt s} {α β : s.V → b.Λ}
    {p u : (s.V → Loc) × (s.V → Loc)}

theorem sign_cancel (w x y z : ZMod 2) (a b c : ℂ) :
    (AR.sg (w+x) * a * (AR.sg (x+y) * b)) * (c * AR.sg (z+y)) =
      AR.sg (w+z) * (a*b*c) := by
  rw [z_add,z_add,z_add,z_add]
  calc
    _ = AR.sg w * AR.sg z * (a*b*c) * ((AR.sg x * AR.sg x) * (AR.sg y * AR.sg y)) := by ring
    _ = _ := by rw [z_sq,z_sq,one_mul,mul_one]

theorem sit_move (h : Crosses (double e) (joint e) A B)
    (b : SBas D) (β α : s.V → b.Λ) :
    sit b s B (relocate e β) (relocate e α) =
      AR.sg (supportSign b e β + supportSign b e α) * sit b s A β α := by
  unfold sit
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (double e),Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp (double e),Finset.sum_mul,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_apply,conjTranspose_apply,Um_move,Um_move,h,StarMul.star_mul,z_star]
  exact sign_cancel _ _ _ _ _ _ _

theorem letter_move (hD : D.Good) (he : r.fr.u = e) (hl : l.X D ⊆ r.fr.X)
    (ε : ℝ) (hor : Bool) (b : SBas D) (β α : s.V → b.Λ) :
    sit b s ((r.letM l).mat D ε hor) (relocate e β) (relocate e α) =
      AR.sg (supportSign b e β + supportSign b e α) * sit b s (l.mat D ε hor) β α :=
  sit_move (translate_matrix hD he hl ε hor).2 b β α

theorem letter_norm (hD : D.Good) (he : r.fr.u = e) (hl : l.X D ⊆ r.fr.X)
    (ε : ℝ) (hor : Bool) (b : SBas D) (β α : s.V → b.Λ) :
    ‖sit b s ((r.letM l).mat D ε hor) (relocate e β) (relocate e α)‖ =
      ‖sit b s (l.mat D ε hor) β α‖ := by
  rw [letter_move hD he hl,norm_mul]
  unfold AR.sg
  split <;> simp

#print axioms letter_move
#print axioms letter_norm
end FH.CY.GT
