import FH.CT_Band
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


abbrev Point := ℝ × ℝ × ℝ

def Inside (A : Tile d J L) (p : Point) : Prop :=
  A.s.Band p.1 ∧ A.s.Band p.2.1 ∧ A.t.Band p.2.2

def trans (A : Tile d J L) (B : Tile e K L) (p : Point) : Point :=
  (p.1+A.s.off B.s,p.2.1+A.s.off B.s,p.2.2+A.t.off B.t)

lemma slide (B : Tile e K L) {p : Point} (h : A.Inside p) : B.Inside (A.trans B p) :=
  ⟨h.1.slide _,h.2.1.slide _,h.2.2.slide _⟩

lemma undo_pt (A : Tile d J L) (B : Tile e K L) (p : Point) :
    B.trans A (A.trans B p) = p := by
  simp [trans,Axis.off_neg A.s B.s,Axis.off_neg A.t B.t]

def Unit (i : Fin d) (t : ℝ) : Prop := i.val ≤ t ∧ t ≤ (i.val:ℝ)+1

lemma at_pos (x : RC d J) : Unit x.1.1.1 (pos x).1 ∧ Unit x.1.1.2 (pos x).2.1 ∧
    Unit x.1.2 (pos x).2.2 := by
  simp only [Unit,pos]
  refine ⟨?_,?_,?_⟩ <;> split <;> constructor <;> linarith

lemma inside {x : RC d J} (h : x ∈ A.W) : A.Inside (pos x) :=
  ⟨(mem.1 h).1.band (at_pos x).1, (mem.1 h).2.1.band (at_pos x).2.1,
   (mem.1 h).2.2.band (at_pos x).2.2⟩

lemma xy_eq (B : Axis e L) {C : Axis d L} {i : Fin d} (h : C.Pad i.val) :
    ((C.push B i).val:ℝ) = i.val + (C.off B : ℝ) := by exact_mod_cast Axis.cast B h

lemma pos_map (B : Tile e K L) {x : RC d J} (h : A.Wide x.1) :
    pos ((A.gate B).phi x) = A.trans B (pos x) := by
  have e₁ : ((((A.gate B).phi x).1.1.1.val):ℝ) = x.1.1.1.val + (A.s.off B.s:ℝ) := xy_eq B.s h.1
  have e₂ : ((((A.gate B).phi x).1.1.2.val):ℝ) = x.1.1.2.val + (A.s.off B.s:ℝ) := xy_eq B.s h.2.1
  have e₃ : ((((A.gate B).phi x).1.2.val):ℝ) = x.1.2.val + (A.t.off B.t:ℝ) := xy_eq B.t h.2.2
  simp only [pos,trans,e₁,e₂,e₃,show ((A.gate B).phi x).2 = x.2 from rfl]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

end Tile
#print axioms Tile.pos_map
end FH.CT
