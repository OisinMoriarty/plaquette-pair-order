/-
One common stage costs a factor B^16. This includes all five kinds of labels.
-/
import FH.CY_Cluster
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

set_option maxHeartbeats 800000 in
def Pass.newFamily : PairF D (fee B δ 16) y (newFam U F R W j c₀ ε) (newFam V F' R W j c₀ ε) where
  e := u.fam.newIndex R W j c₀ ε U V
  lab := by
    rintro (c|a|⟨k,l⟩)
    · exact u.cluster c
    · exact (u.fam.lab a.1).grow (u.frame.grow _)
    have p := u.eligible l.1 l.2
    fin_cases k
    · exact p.failed
    · exact p.trueResidual
    exact p.dummyResidual

omit u in
def StagePair (D : Domain M) (c : Cst) (R₀ : ℝ) (y : Fld) (F : Fam M g) (F' : Fam M 0)
    (j : ℕ) (δ : ℝ) :=
  Nonempty (PairP D δ y (stage c R₀ F j).1 (stage c R₀ F' j).1) ∧
  Nonempty (PairF D δ y (stage c R₀ F j).2 (stage c R₀ F' j).2)

omit u in
def Ready (D : Domain M) (c : Cst) (R₀ : ℝ) (B : ℝ) (y : Fld) (F : Fam M g) (j : ℕ) :=
  Side D B (c.Rj R₀ j) c.c₀ (c.eps R₀ j) (2^j) j y (stage c R₀ F j).1 (stage c R₀ F j).2

omit u in
theorem paired_step {c : Cst} {R₀ : ℝ}
    (h : StagePair D c R₀ y F F' j δ) (v : Frame D g δ B (c.Rj R₀ j) (c.eps R₀ j) y)
    (s : Ready D c R₀ B y F j) (s' : Ready D c R₀ B y F' j) :
    StagePair D c R₀ y F F' (j+1) (fee B δ 16) := by
  obtain ⟨⟨p⟩,⟨f⟩⟩ := h
  let r := Pass.mk v s s' p f
  exact ⟨⟨r.newPotential⟩,⟨r.newFamily⟩⟩

#print axioms paired_step
end FH.CY
