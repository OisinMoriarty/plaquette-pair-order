/-
Reflection in the horizontal plane t = j/2 preserves support inclusion, including the half-open cell convention used in the proof.
-/
import FH.DT_MirrorWord
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


def flipBox (j : ℤ) (Q : Box) := slab Q ((j:ℝ)-Q.t1) ((j:ℝ)-Q.t0)
  (sub_lt_sub_left (by unfold Box.t1; linarith [Q.hlen]) _)

@[simp] theorem flip_start (j : ℤ) (Q : Box) : (flipBox j Q).t0 = (j:ℝ)-Q.t1 := rfl
@[simp] theorem flip_end (j : ℤ) (Q : Box) : (flipBox j Q).t1 = (j:ℝ)-Q.t0 := slab_end ..
@[simp] theorem flip_len (j : ℤ) (Q : Box) : (flipBox j Q).len = Q.len := by
  simp [flipBox,slab,Box.t1]

def flipCell (j : ℤ) (z : Cell) : Cell := (z.1, j-z.2-1)

def flipSupport (j : ℤ) : Finset Cell ≃ Finset Cell :=
  Function.Involutive.toPerm (fun Y : Finset Cell => Y.image (flipCell j)) (by
    intro Y
    dsimp only
    have h : flipCell j ∘ flipCell j = id := by
      funext z
      dsimp [flipCell]
      congr 1
      omega
    rw [Finset.image_image,h,Finset.image_id])

theorem flip_shift (j : ℤ) (X : Finset Cell) : flipSupport j X =
    shiftCells 0 j (X.image fun z => (z.1,-z.2-1)) := by
  change X.image (flipCell j) = _
  simp only [shiftCells,Finset.image_image]
  congr 1
  funext z
  simp [flipCell]
  omega

theorem enclosed (k : ℤ) (s t : ℝ) :
    cellTime k ⊆ Set.Icc s t ↔ s ≤ k ∧ (k:ℝ)+1 ≤ t := by
  constructor
  · intro h
    refine ⟨(h (show (k:ℝ) ∈ cellTime k from ⟨le_rfl,by linarith⟩)).1, ?_⟩
    by_contra! u
    have ht : (k:ℝ) ≤ t := (h (show (k:ℝ) ∈ cellTime k from ⟨le_rfl,by linarith⟩)).2
    have := (h (show ((k:ℝ)+1+t)/2 ∈ cellTime k from ⟨by linarith,by linarith⟩)).2
    linarith
  · exact fun ⟨a,b⟩ _ ⟨c,d⟩ => ⟨a.trans c,d.le.trans b⟩

theorem flip_inside (j : ℤ) (Q : Box) (X : Finset Cell) :
    (flipBox j Q).inside (flipSupport j X) ↔ Q.inside X := by
  change (flipBox j Q).inside (X.image (flipCell j)) ↔ _
  simp only [Box.inside,Finset.forall_mem_image,enclosed,flip_start,flip_end]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  change z.1 ∈ Q.sites ∧ _ ↔ z.1 ∈ Q.sites ∧ _
  apply and_congr_right'
  dsimp only [flipCell]
  push_cast
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.flip_inside


