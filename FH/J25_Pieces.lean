/- Integer cuts in a long tangential direction. A final piece may
   have nonintegral temporal length. -/
import FH.J24_Avg
import FH.J23_Draw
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


def size (E : Patch) : Fin 3 → ℝ := ![E.w,E.h,E.dt]

def left (E : Patch) (i : Fin 3) (m : ℕ) : Patch :=
  if i = 0 then wx E m else if i = 1 then wy E m else wt E m

def right (E : Patch) (i : Fin 3) (m : ℕ) : Patch :=
  if i = 0 then {E with x := E.x+m, w := E.w-m}
  else if i = 1 then {E with y := E.y+m, h := E.h-m}
  else {E with t := E.t+m, dt := E.dt-m}

lemma left_dir (E : Patch) (i : Fin 3) (m : ℕ) : (left E i m).dir = E.dir := by
  fin_cases i <;> rfl

lemma right_dir (E : Patch) (i : Fin 3) (m : ℕ) : (right E i m).dir = E.dir := by
  fin_cases i <;> rfl

lemma left_size (E : Patch) (i j : Fin 3) (m : ℕ) :
    size (left E i m) j = if i = j then (m:ℝ) else size E j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma right_size (h : (m:ℝ) ≤ size E i₀) (j : Fin 3) :
    size (right E i₀ m) j = if i₀ = j then size E j - m else size E j := by
  fin_cases i₀ <;> fin_cases j <;> try rfl
  · change (m:ℝ) ≤ E.w at h
    exact Nat.cast_sub (show m ≤ E.w by exact_mod_cast h)
  · change (m:ℝ) ≤ E.h at h
    exact Nat.cast_sub (show m ≤ E.h by exact_mod_cast h)

lemma pieces_in (h : (m:ℝ) ≤ size E i₀) (a : E.Inside V d D₀) :
    (left E i₀ m).Inside V d D₀ ∧ (right E i₀ m).Inside V d D₀ := by
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := a
  have p : (0:ℝ) ≤ m := Nat.cast_nonneg _
  fin_cases i₀
  · change (m:ℝ) ≤ E.w at h
    have u : m ≤ E.w := by exact_mod_cast h
    simp [Patch.Inside,left,right,wx,Nat.cast_sub u]
    repeat' first | constructor | linarith
  · change (m:ℝ) ≤ E.h at h
    have u : m ≤ E.h := by exact_mod_cast h
    simp [Patch.Inside,left,right,wy,Nat.cast_sub u]
    repeat' first | constructor | linarith
  · change (m:ℝ) ≤ E.dt at h
    simp [Patch.Inside,left,right,wt]
    repeat' first | constructor | linarith

end FH.J25
#print axioms FH.J25.pieces_in
