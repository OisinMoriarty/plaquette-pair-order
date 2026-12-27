/-
An explicit volume-preserving reindexing of ordered event times and amplitudes by reflection.
-/
import FH.DT_MirrorDensity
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


variable {n : ℕ} {ts : Fin n → ℝ}

def flipTs (j : ℤ) (ts : Fin n → ℝ) (i : Fin n) := -ts i.rev + j
def flipEv (n : ℕ) : Equiv.Perm (Fin n → FreeEvent) :=
  Function.Involutive.toPerm (fun ev i => rev (ev i.rev)) (by
    intro ev
    funext i
    simp [double])

theorem reindex (j : ℤ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    lst (flipTs j ts) (flipEv n ev) = turn j (lst ts ev) := by
  apply List.ext_getElem
  · simp [turn,lst]
  intro i h k
  simp only [lst,turn,List.getElem_ofFn,List.getElem_reverse,List.getElem_map]
  simp [flipEv,flipTs,atJ,Fin.rev,Nat.sub_sub,show 1+i = i+1 by omega]

theorem mem_sx (j : ℤ) :
    flipTs j ts ∈ Sx ((j:ℝ)-t) ((j:ℝ)-s) n ↔ ts ∈ Sx s t n := by
  constructor
  · rintro ⟨strict,b⟩
    constructor
    · intro x y h
      have p := strict (Fin.rev_lt_rev.2 h)
      simp only [flipTs,Fin.rev_rev] at p
      linarith
    intro i
    have p := b i.rev
    simp only [flipTs,Fin.rev_rev] at p
    constructor <;> linarith
  · rintro ⟨strict,b⟩
    constructor
    · exact fun _ _ h => add_lt_add_right (neg_lt_neg (strict (Fin.rev_lt_rev.2 h))) _
    intro i
    have p := b i.rev
    unfold flipTs
    constructor <;> linarith

theorem preserving (s t : ℝ) (j : ℤ) (n : ℕ) :
    MeasurePreserving (flipTs j) (volume.restrict (Sx s t n))
      (volume.restrict (Sx ((j:ℝ)-t) ((j:ℝ)-s) n)) := by
  have u : MeasurePreserving (flipTs j : (Fin n → ℝ) → _) volume volume :=
    (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun _ => (j:ℝ))).comp
      ((Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).comp (perm_mp Fin.revPerm))
  have e : (flipTs j) ⁻¹' Sx ((j:ℝ)-t) ((j:ℝ)-s) n = Sx s t n := Set.ext fun _ => mem_sx j
  exact e ▸ u.restrict_preimage (Sx_meas _ _ n)

end Mirror
end FH.DT
#print axioms FH.DT.Mirror.preserving

