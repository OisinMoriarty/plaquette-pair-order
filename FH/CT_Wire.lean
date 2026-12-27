import FH.CT_Trace
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Tags
open Classical

def wire (c : Sl d × Fin J) (L : ℕ) : Finset (MkB d J) :=
  {.ps c.1 c.2, .ps c.1 (tj J (c.2.val+1))} ∪
  (Finset.range (max 1 L)).biUnion fun l =>
    {.ed (c,none) (2,c.1,l) true, .ed (station c.1 c.2.val) (2,c.1,l) false,
      .ed (station c.1 (c.2.val+1)) (2,c.1,l) false}

def W (x : Pl d) (j : Fin J) (z : Token d J) : Prop :=
  (station x j.val,Role.ps) = z ∨ (station x (j.val+1),Role.ps) = z ∨
  (((x,j),none),Role.ed) = z ∨ (station x j.val,Role.ed) = z ∨
  (station x (j.val+1),Role.ed) = z

lemma see_wire {L : ℕ} {c : Sl d × Fin J} {p : Token d J} :
    See (wire c L) p ↔ W c.1 c.2 p := by
  have u : token (MkB.ps c.1 c.2) = (station c.1 (c.2.val:ℤ),.ps) := rfl
  simp only [wire,W,see_union,see_bi,see_insert,see_singleton,see_ed,stamp,
    some_spoke,u,or_assoc]
  rfl


variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

def level (j : Fin J) (χ : Bool) : ℝ :=
  if χ then (j.val : ℝ) else (((j.val+1)%J:ℕ):ℝ)
def localSet (b : SBas D) (ε : ℝ) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (ω : (Ysy b ε hor d).Ω) (χ : Bool) (i : Fin ω.1.1) (x : Sl d)
    (hu : 0 < ω.2 i ∧ ω.2 i < J) : Finset (MkB d J) :=
  let w := ω.1.2.1 i
  let X := (Ysy b ε hor d).X w.1
  vertex X x (lvl χ (ω.2 i)) ⟨ω.2 i,hu⟩ (b.prox (w.2.1 x)) (b.prox (w.2.2 x)) w.1.src
    i.val ((b.prox (w.2.2 x)).n - (b.prox (w.2.1 x)).n - w.1.src).natAbs
    (flw d X (fun y => b.nu' (w.2.2 y) - b.nu' (w.2.1 y) - w.1.src) + X.card - 1)
    (∀ y ∈ X, x ≤ y)

theorem mk (ω : (Y₁).Ω) (χ : Bool) :
    mkB b ε hor d J (ω,χ) =
      (Finset.univ.biUnion fun i => if hu : 0 < ω.2 i ∧ ω.2 i < J then
        ((Y₁).X (ω.1.2.1 i).1).biUnion fun x => localSet b ε hor d J ω χ i x hu
        else ∅) ∪
      (Finset.univ.biUnion fun c : Sl d × Fin J =>
        if stt ω (level c.2 χ) c.1 = none then ∅
        else wire c (Dfl b (stt ω (level c.2 χ) c.1)).natAbs) := rfl
end Tags

#print axioms Tags.mk
end FH.CT
