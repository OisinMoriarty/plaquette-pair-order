import FH.CT_Order
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

namespace Room
variable (h : Room a b ε hor ω)
include h


lemma sign (i : Fin ω.1.1) : sgnv (a.move b ε hor ω) i = sgnv ω i := by
  unfold sgnv
  apply h.spotSum i
  intro x hx
  have u := (h.spot i).1 hx
  rw [h.input i u,h.output i u]
  congr 1
  rw [Finset.sum_filter,Finset.sum_filter]
  apply a.points.sums
  · intro y hy
    rw [h.stk_out _ hy]
    split <;> rfl
  · intro y hy
    rw [h.stack]
    have e : a.xy.fr.push none (stk (Y:=Y₁) ω.1.2.1 ω.1.2.2 i.val) y = none := if_neg hy
    rw [e]
    split <;> rfl
  · intro y hy
    rw [h.stack]
    have e : a.xy.fr.push none (stk (Y:=Y₁) ω.1.2.1 ω.1.2.2 i.val) (a.points.u y) =
        stk ω.1.2.1 ω.1.2.2 i.val y := Frame.push_on _ _ hy
    rw [e]
    refine if_congr ?_ rfl rfl
    exact and_congr (not_congr (h.member i hy)) (sort_lt (a:=a) hy u)

lemma degree : dtot (a.move b ε hor ω) = dtot ω := by
  exact Finset.sum_congr rfl fun i _ => a.xy.deg (ω.1.2.1 i).1

lemma amp₀ (i : Fin ω.1.1) :
    (Y₂).m0 ((a.move b ε hor ω).1.2.1 i).1 ((a.move b ε hor ω).1.2.1 i).2.2
      ((a.move b ε hor ω).1.2.1 i).2.1 =
    (Y₁).m0 (ω.1.2.1 i).1 (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1 := by
  simp only [Ysy]
  rw [h.enter]
  simp only [move,disc,atom,a.xy.skew,a.xy.deg]

lemma amp₁ (i : Fin ω.1.1) :
    (Y₂).m1 ((a.move b ε hor ω).1.2.1 i).1 ((a.move b ε hor ω).1.2.1 i).2.2
      ((a.move b ε hor ω).1.2.1 i).2.1 =
    (Y₁).m1 (ω.1.2.1 i).1 (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1 := by
  simp only [Ysy]
  rw [h.enter]
  simp only [move,disc,atom,a.xy.skew,a.xy.deg]
end Room
end Gate

#print axioms Gate.Room.sign
end FH.CT
