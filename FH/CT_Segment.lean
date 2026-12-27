import FH.CT_Distance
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
namespace Axis
variable {A : Axis d L} {B : Axis e L}


structure Segment (A : Axis d L) (c w : ℝ) : Prop where
  pos : 0 < w
  len : w ≤ 2*L
  left : (A.o:ℝ)-L ≤ c-w/2
  right : c+w/2 ≤ (A.o:ℝ)+2*L

namespace Segment

variable {c w : ℝ} (h : A.Segment c w)
include h

lemma shift (B : Axis e L) : B.Segment (c+A.off B) w := by
  refine ⟨h.pos,h.len,?_,?_⟩ <;> simp only [Axis.off,Int.cast_sub] <;> linarith [h.left,h.right]

lemma sides : 0 < c-w/2 ∧ c+w/2 < d := by
  have := A.bounds
  constructor <;> linarith [h.left,h.right]

lemma diff {x : ℝ} (g : A.Broad x) : cdf d (x-c) = x-c := by
  have := A.bounds
  unfold Broad at g
  apply Axis.cdf_eq (NeZero.pos d)
  rw [abs_lt]; constructor <;> linarith [h.pos,h.left,h.right]

lemma bead {x : ℝ} (g : 0 ≤ x ∧ x ≤ d) (p : |cdf d (x-c)| ≤ w/2+1/2) :
    |x-c| ≤ w/2+1/2 := by
  have := A.bounds
  apply CN.cdf_small (NeZero.pos d) p
  rw [abs_lt]; constructor <;> linarith [h.pos,h.left,h.right]

lemma wide {x : ℝ} (p : |x-c| ≤ w/2+1/2) : A.Broad x := by
  have := A.bounds
  obtain ⟨_,_⟩ := abs_le.1 p
  unfold Broad; constructor <;> linarith [h.left,h.right]

lemma pad {i : Fin d} {x : ℝ} (g : Tile.Unit i x) (p : |cdf d (x-c)| ≤ w/2+1/2) :
    A.Pad i.val := by
  have bd : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  have e := abs_le.1 (h.bead ⟨le_trans (Nat.cast_nonneg _) g.1,g.2.trans bd⟩ p)
  have := A.bounds
  unfold Tile.Unit at g
  have u : (A.o:ℝ)-2*L ≤ i.val ∧ (i.val:ℝ) ≤ A.o+3*(L:ℝ) := by
    constructor <;> linarith [h.left,h.right]
  exact_mod_cast u

lemma within {x : ℝ} (g : 0 ≤ x ∧ x ≤ d) :
    |cdf d (x-c)| < w/2 ↔ |x-c| < w/2 := by
  constructor
  · intro p
    have q := h.bead g (by linarith)
    rwa [h.diff (h.wide q)] at p
  · exact fun p => (cdf_le (by exact_mod_cast NeZero.pos d) _).trans_lt p

end Segment
end Axis
#print axioms Axis.Segment.within
end FH.CT
