import FH.CT_Segment
import FH.SY_LawAll
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}


def center (Q : Box) : Point :=
  (Q.x1 + ((Q.L1:ℝ)-1)/2, Q.x2+((Q.L2:ℝ)-1)/2, Q.t0+Q.len/2)

def box (A : Tile d J L) (B : Tile e K L) (Q : Box) : Box :=
  SY.shiftBox (A.shift B) (A.t.off B.t) Q

lemma box_back (A : Tile d J L) (B : Tile e K L) (Q : Box) :
    B.box A (A.box B Q) = Q := by
  have e₁ : B.shift A = -(A.shift B) := Prod.ext (Axis.off_neg _ _) (Axis.off_neg _ _)
  rw [box,box,e₁,Axis.off_neg A.t B.t,Int.cast_neg,SY.shiftBox_inv]

lemma center_box (A : Tile d J L) (B : Tile e K L) (Q : Box) :
    center (A.box B Q) = A.trans B (center Q) := by
  unfold center trans box shift SY.shiftBox
  simp only [Int.cast_add]; exact Prod.ext (by dsimp; ring)
    (Prod.ext (by dsimp; ring) (by dsimp; ring))

structure Inner (A : Tile d J L) (Q : Box) : Prop where
  x : A.s.Segment (center Q).1 Q.L1
  y : A.s.Segment (center Q).2.1 Q.L2
  t : A.t.Segment (center Q).2.2 Q.len

lemma Inner.shifted {Q : Box} (h : A.Inner Q) (B : Tile e K L) :
    B.Inner (A.box B Q) := by
  constructor <;> rw [center_box]
  · exact h.x.shift _
  · exact h.y.shift _
  · exact h.t.shift _

lemma trial_segment {V : Axis d L} {a c w r s : ℝ} (ha : V.Band a) (h₃ : 3000 ≤ r)
    (hl : 2*r+1/2 < L+1) (hs : r ≤ s ∧ s ≤ 2*r)
    (hw : |w-s| ≤ 128) (hc : |c-a| ≤ s/8+257) : V.Segment c w := by
  have h₁ := abs_le.1 hw
  have h₂ := abs_le.1 hc
  unfold Axis.Band at ha
  constructor <;> linarith

lemma inner_trial {a : Point} {r : ℝ} {Q : Box} (ha : A.Inside a)
    (h₃ : 3000 ≤ r) (hl : 2*r+1/2 < L+1) (ht : Tb a r Q) : A.Inner Q := by
  refine ⟨trial_segment ha.1 h₃ hl ht.s1 ht.L.2 ht.x1,
    trial_segment ha.2.1 h₃ hl ht.s1 ?_ ht.x2,
    trial_segment ha.2.2 h₃ hl ht.s1 ?_ (by exact ht.t.trans (by linarith))⟩
  · rw [← ht.L.1]; exact ht.L.2
  · rw [ht.len,sub_self,abs_zero]; norm_num

end Tile
#print axioms Tile.inner_trial
end FH.CT
