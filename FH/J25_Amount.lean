/- Linear price for a short side of length at most N. -/
import FH.J25_Fee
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


lemma amount (u : 0 < U) (pa : 0 < a) (hr : 1 ≤ r) (hrd : r ≤ d) (hrn : r ≤ N)
    {σ : ℝ} (s : 0 ≤ σ) :
    r^2*a + r^2/a * (U * (a^2 + r^(σ-1))) ≤ r/2 * fee U a d σ N := by
  have p : 0 < r := zero_lt_one.trans_le hr
  have d0 : 0 < d := p.trans_le hrd
  have h : 0 < N := p.trans_le hrn
  calc
    _ = r*((1+U)*(a*r) + U*(r^σ/a)) := by
      rw [Real.rpow_sub p _ _,Real.rpow_one]
      field_simp
      ring
    _ ≤ r*((1+U)*(a*N) + (1+U)*(d^σ/a)) := by
      have a1 := Real.rpow_le_rpow p.le hrd s
      have a2 : U ≤ 1+U := by linarith
      gcongr
    _ = r/2 * fee U a d σ N := by unfold fee; ring

lemma fee_nonneg {σ : ℝ} (u : 0 < U) (pa : 0 < a) (d0 : 0 < d) (h : 0 < N) :
    0 ≤ fee U a d σ N := by unfold fee; positivity

end FH.J25
#print axioms FH.J25.amount
