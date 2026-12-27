import FH.CT_Pos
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


lemma Unit.reach {C : Axis d L} {i : Fin d} {x t : ℝ} (g : Unit i x)
    (p : C.Band t) (r : |cdf d (x-t)| ≤ L+1) : C.Pad i.val := by
  have bd : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  obtain ⟨h₁,h₂⟩ := abs_le.1 (Axis.small ⟨le_trans (Nat.cast_nonneg _) g.1,g.2.trans bd⟩ p r)
  have := C.bounds
  unfold Unit at g; unfold Axis.Band at p
  have u : (C.o:ℝ)-2*L ≤ i.val ∧ (i.val:ℝ) ≤ C.o+3*(L:ℝ) := by
    constructor <;> linarith
  exact_mod_cast u

def dst (p q : Point) : ℝ :=
  max |p.1-q.1| (max |p.2.1-q.2.1| |p.2.2-q.2.2|)

lemma dist {p : Point} {x : RC d J} (g : A.Wide x.1) (h : A.Inside p) :
    dP d J (pos x) p = dst (pos x) p := by
  unfold dP dst
  rw [Axis.diff (g.1.broad (at_pos x).1) h.1,
      Axis.diff (g.2.1.broad (at_pos x).2.1) h.2.1,
      Axis.diff (g.2.2.broad (at_pos x).2.2) h.2.2]

lemma dist_eq (B : Tile e K L) {p : Point} {x : RC d J} (g : A.Wide x.1) (h : A.Inside p) :
    dP e K (pos ((A.gate B).phi x)) (A.trans B p) = dP d J (pos x) p := by
  have m : B.Wide ((A.gate B).phi x).1 :=
    ⟨g.1.fwd _,g.2.1.fwd _,g.2.2.fwd _⟩
  rw [dist m (slide B h),dist g h,pos_map B g]
  simp [dst,trans]

lemma near {p : Point} {x : RC d J} (h : A.Inside p)
    (u : dP d J (pos x) p ≤ L+1) : A.Wide x.1 := by
  rw [dP,max_le_iff,max_le_iff] at u
  exact ⟨(at_pos x).1.reach h.1 u.1,(at_pos x).2.1.reach h.2.1 u.2.1,
    (at_pos x).2.2.reach h.2.2 u.2.2⟩

end Tile
#print axioms Tile.dist_eq
#print axioms Tile.near
end FH.CT
