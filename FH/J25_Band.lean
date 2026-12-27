/- A strip has one distinguished long axis. -/
import FH.J25_Pieces
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J25
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}


structure Band (E : Patch) (i : Fin 3) (r : ℝ) : Prop where
  axis : i ≠ E.dir
  nn : 0 ≤ E.dt
  len : r/2 ≤ size E i
  short : ∀ j, j ≠ E.dir → i ≠ j → r/2 ≤ size E j ∧ size E j ≤ 2*r

lemma Band.end (h : Band E i₀ r) (l : size E i₀ ≤ 2*r) : E.Sized r := by
  have a (j : Fin 3) (x : E.dir ≠ j) : r/2 ≤ size E j ∧ size E j ≤ 2*r := by
    by_cases u : i₀ = j
    · subst j; exact ⟨h.len,l⟩
    · exact h.short _ x.symm u
  exact ⟨h.nn,a 0,a 1,a 2⟩

lemma Band.left (h : Band E i₀ r) (l : r/2 ≤ m) :
    Band (left E i₀ m) i₀ r := by
  refine ⟨by rw [left_dir]; exact h.axis,?_,?_,?_⟩
  · change 0 ≤ size _ 2
    rw [left_size]
    split
    · exact Nat.cast_nonneg _
    · exact h.nn
  · rw [left_size,if_pos rfl]; exact l
  · intro j x y
    rw [left_dir] at x
    rw [left_size,if_neg y]
    exact h.short j x y

end FH.J25
#print axioms FH.J25.Band.left
