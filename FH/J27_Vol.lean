/- The exact volume used by concentration, including the extra spatial
   plane. -/
import FH.J27_Dim
import FH.J27_Area
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J27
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

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}


lemma volume_bound (e : Setup Q k cp o E r n) (h : Rounded E r) (V : Box) :
    |(e.test V).vol - n*r^2| ≤ 2000*Q.s^2 := by
  have cases' : E.dir = 0 ∨ E.dir = 1 ∨ E.dir = 2 := by omega
  have p : 0 ≤ (1:ℝ) := zero_le_one
  rcases cases' with u|u|u
  · rw [e.test_x u]
    simp only [Box.vol,box,wx,Nat.cast_add,Nat.cast_one]
    exact cubic e.span e.upper p le_rfl (h 1 (by simp [u]))
      (h 2 (by simp [u])) (e.dims 2 (by simp [u]))
  · rw [e.test_y u]
    simp only [Box.vol,box,wy,Nat.cast_add,Nat.cast_one]
    rw [mul_comm (E.w:ℝ)]
    exact cubic e.span e.upper p le_rfl (h 0 (by simp [u]))
      (h 2 (by simp [u])) (e.dims 2 (by simp [u]))
  · rw [e.test_t u]
    simp only [Box.vol,box,push]
    have a := cubic e.span e.upper (le_refl 0) p (h 0 (by simp [u]))
      (h 1 (by simp [u])) (e.dims 1 (by simp [u]))
    dsimp [size] at a
    rw [add_zero] at a
    rw [mul_comm _ (n:ℝ),← mul_assoc]
    exact a

end FH.J27
#print axioms FH.J27.volume_bound
