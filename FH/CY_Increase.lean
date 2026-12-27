/-
Match the countable new potential indices and control the residual factors on larger footprints.
-/
import FH.CY_Trial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable (u : Pass D g δ B R c₀ ε W j y U V F F')
include u

def PairF.el (p : PairF D δ y F F') (W : ℕ) : Eligible F W ≃ Eligible F' W :=
  p.e.subtypeEquiv fun a => (p.lab a).elig

def Pass.inc : PairP D (fee B δ 10) y (Vpot U F R W j) (Vpot V F' R W j) where
  e := u.fam.el W
  S i := congrArg (fun a => M.B a (4*R)) (u.fam.lab i.1).anchor
  b i := (F.lab i.1).A * fee B δ 9
  nonneg i := mul_nonneg (u.side.lab i.1).pos (u.frame.nonneg 9)
  sum := u.side.sum.mul_right _
  bound := by
    change (∑' i : Eligible F W, (F.lab i.1).A * fee B δ 9) ≤ _
    rw [tsum_mul_right,fee_succ _ _ 9,mul_comm (fee B δ 9)]
    exact mul_le_mul_of_nonneg_right u.side.cost (u.frame.nonneg 9)
  val i _ _ p := (u.eligible i.1 i.2).ga p

def Pass.newPotential : PairP D (fee B δ 16) y (U.add (Vpot U F R W j))
    (V.add (Vpot V F' R W j)) :=
  (u.potential.plus u.inc).grow ((add_le_add (u.frame.grow 10) le_rfl).trans
    ((u.frame.split 10).trans (u.frame.mono (by decide : 10+1 ≤ 16))))

theorem Pass.residual (t : TC M a R Q) (k : D.good (M.B a (32*R)) ω G) :
    ‖resF U F R W j Q y ω G - resF V F' R W j Q y ω G‖ ≤ fee B δ 11 := by
  have q : ∀ i, ¬Disjoint ((Vpot U F R W j).sup i) (M.cells Q) →
      (Vpot U F R W j).sup i ⊆ M.B a (32*R) := by
    intro i h
    exact u.side.geom.far (F.lab i.1).anchor a fun r => h (Disjoint.mono_right t.sub r)
  unfold resF
  rw [sub_sub_sub_cancel_left,norm_sub_rev,fee_succ _ _ 10]
  refine u.frame.exp_compare (by rw [norm_neg];exact u.side.add t _ _)
    (by rw [norm_neg];exact u.ref.add t _ _) ?_
  simpa only [neg_sub_neg,norm_sub_rev] using u.inc.on q k

#print axioms Pass.newPotential
#print axioms Pass.residual
end FH.CY
