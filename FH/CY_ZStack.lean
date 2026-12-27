/-
Parity of the full site states, including successful sites of the inserted letter.
-/
import FH.CY_ZFull
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC FH.PB FH.AR
variable {d : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {i : Fin ω.1.1} {x : Sl d}
local notation "𝐘" => Ysy b ε hor d

variable {e : Sl d ≃ Sl d}

def stackParity (ω : (Ysy b ε hor d).Ω) (k : ℕ) (x : Sl d) :=
  b.par ((stk ω.1.2.1 ω.1.2.2 k x).getD (b.lab .e))

theorem masked (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ)
    (l : b.Λ) :
    b.par ((mask (Y:=Ysy b ε hor d) l).getD (b.lab .e)) = b.par l := by
  change b.par ((if b.succ l then none else some l).getD _) = _
  split
  · rename_i h
    unfold SBas.succ at h
    obtain ⟨a,rfl⟩ := of_decide_eq_true h
    exact (par_lab b hD .e).trans (par_lab b hD a).symm
  rfl

theorem entering (hD : D.Good) (hw : Valid true ω) (i : Fin ω.1.1) :
    b.par ∘ fromS ω i = stackParity ω i := by
  funext x
  unfold Function.comp fromS install stackParity
  split
  · rename_i h
    rw [hw.inp i x h]
    exact (masked hD b ε hor d _).symm
  rfl

theorem leaving (hD : D.Good) (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) :
    b.par ∘ intoS ω i = stackParity ω (i.val+1) := by
  funext x
  unfold Function.comp intoS install stackParity
  simp only [stk,dif_pos i.isLt]
  by_cases h : x ∈ 𝐘.X (ω.1.2.1 i).1
  · rw [if_pos h,if_pos h]
    exact (masked hD b ε hor d _).symm
  rw [if_neg h,if_neg h]

def stageSign (e : Sl d ≃ Sl d) (ω : (Ysy b ε hor d).Ω) (k : ℕ) :=
  inversions (ord (FHG.tor d)) e (stackParity ω k)

theorem wrap_sign (hw : Valid true ω) (e : Sl d ≃ Sl d) :
    stageSign e ω ω.1.1 = stageSign e ω 0 := by
  have h : stk ω.1.2.1 ω.1.2.2 ω.1.1 = ω.1.2.2 := hw.seam
  unfold stageSign
  congr 1
  funext x
  rw [stackParity,stackParity,h,stk]

#print axioms entering
#print axioms leaving
#print axioms wrap_sign
end FH.CY.GT
