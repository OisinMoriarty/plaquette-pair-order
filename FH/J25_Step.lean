/- A cut at the integer part of the short length removes at least
   half that length, leaving an admissible strip. -/
import FH.J25_Band
import FH.J25_Union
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


lemma Band.right (h : Band E i₀ r) (q : (m:ℝ) ≤ size E i₀) (l : r/2 ≤ size E i₀ - m) :
    Band (right E i₀ m) i₀ r := by
  refine ⟨by rw [right_dir]; exact h.axis,?_,?_,?_⟩
  · change 0 ≤ size _ 2
    rw [right_size q]
    split
    · subst i₀
      exact sub_nonneg.mpr q
    · exact h.nn
  · rw [right_size q,if_pos rfl]; exact l
  · intro j x y
    rw [right_dir] at x
    rw [right_size q,if_neg y]
    exact h.short j x y

lemma floor (h : 1 ≤ r) :
    1 ≤ (⌊r⌋₊:ℝ) ∧ r/2 ≤ (⌊r⌋₊:ℝ) ∧ (⌊r⌋₊:ℝ) ≤ r := by
  have a : 1 ≤ (⌊r⌋₊:ℝ) := by exact_mod_cast (show 1 ≤ ⌊r⌋₊ from Nat.le_floor (by simpa))
  exact ⟨a,by linarith [Nat.lt_floor_add_one r], Nat.floor_le (by linarith)⟩

end FH.J25
#print axioms FH.J25.Band.right
