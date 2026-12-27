import FH.CT_Scale
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]

/-- Integer origin of a nonwrapping axis. The central interval [o,o+L]
contains cell bases. A wider interval transports incident edges and points. -/
structure Axis (n L : ℕ) where
  o : ℤ
  big : 16 ≤ L
  lo : 4*(L:ℤ) ≤ o
  hi : o+5*L ≤ n

open FH.PB FH.R6
variable {L : ℕ}
namespace Axis
variable {A : Axis d L} {B : Axis e L}


def Core (A : Axis d L) (z : ℤ) : Prop := A.o ≤ z ∧ z ≤ A.o+L
def Pad (A : Axis d L) (z : ℤ) : Prop := A.o-2*L ≤ z ∧ z ≤ A.o+3*L
def off (A : Axis d L) (B : Axis e L) : ℤ := B.o-A.o
def set (A : Axis d L) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i => A.Pad i.val

lemma mem {i : Fin d} : i ∈ A.set ↔ A.Pad i.val := by
  classical
  simp [set]

lemma Core.wide {x : ℤ} (h : A.Core x) : A.Pad x := by unfold Core at h; unfold Pad; omega
lemma Core.adj {x : ℤ} (h : A.Core x) : A.Pad (x+1) := by
  have := A.big; unfold Core at h; unfold Pad; omega

lemma Pad.range {x : ℤ} (h : A.Pad x) : 2 ≤ x ∧ x+2 < d := by
  have := A.big; have := A.lo; have := A.hi
  unfold Pad at h; omega

lemma Pad.shift {x : ℤ} (h : A.Pad x) (B : Axis e L) : B.Pad (x+A.off B) := by
  unfold Pad off; unfold Pad at h; omega

lemma Core.shift {x : ℤ} (h : A.Core x) (B : Axis e L) : B.Core (x+A.off B) := by
  unfold Core off; unfold Core at h; omega

lemma off_neg (A : Axis d L) (B : Axis e L) : B.off A = - A.off B := by unfold off; omega

def push (A : Axis d L) (B : Axis e L) (i : Fin d) := tj e (i.val + A.off B)

lemma cast (B : Axis e L) {i : Fin d} (h : A.Pad i.val) :
    ((A.push B i).val : ℤ) = i.val + A.off B := by
  have := (h.shift B).range
  exact Gate.tj_exact (by omega) (by omega)

lemma Pad.fwd (B : Axis e L) {i : Fin d} (h : A.Pad i.val) : B.Pad (A.push B i).val := by
  rw [cast B h]; exact h.shift B

lemma Core.fwd (B : Axis e L) {i : Fin d} (h : A.Core i.val) : B.Core (A.push B i).val := by
  rw [cast B h.wide]; exact h.shift B

lemma back (B : Axis e L) {i : Fin d} (h : A.Pad i.val) : B.push A (A.push B i) = i := by
  rw [push,cast B h,off_neg A B,add_neg_cancel_right,tj_plain]

def frame (A : Axis d L) (B : Axis e L) : Frame (Fin d) (Fin e) :=
  ⟨A.set,B.set,A.push B,B.push A,
   fun _ h => mem.2 ((mem.1 h).fwd _),fun _ h => mem.2 ((mem.1 h).fwd _),
   fun _ h => back _ (mem.1 h),fun _ h => back _ (mem.1 h)⟩

end Axis
#print axioms Axis.frame
end FH.CT
