/- A fixed tolerance converts the mean square-or-linear trace estimate
   into a positive-part estimate, without introducing 1/a. -/
import FH.J25_Strip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J30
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

open FH.J23 (Frame)
variable {η σ : ℝ}


def debt (η w r x : ℝ) := max 0 (|x| - 2 * η * w * r)

def rate (U η a d σ r : ℝ) := 2 * U / η * (r*a^2 + d^σ)

lemma debt_nn (η w r x : ℝ) : 0 ≤ debt η w r x := le_max_left _ _

lemma debt_add (η w v r x y : ℝ) :
    debt η (w+v) r (x+y) ≤ debt η w r x + debt η v r y := by
  apply max_le (add_nonneg (debt_nn ..) (debt_nn ..))
  have a : |x| - 2*η*w*r ≤ debt η w r x := le_max_right _ _
  have b : |y| - 2*η*v*r ≤ debt η v r y := le_max_right _ _
  linarith only [a,b,abs_add_le x y]

lemma debt_le (p : 0 < η) (q : η ≤ 1) (hr : 1 ≤ r) {w : ℝ} (h : r/2 ≤ w) (x : ℝ) :
    debt η w r x ≤ r^2/η * hfun (x/r^2) := by
  have rp := zero_lt_one.trans_le hr
  apply max_le (mul_nonneg (by positivity) (hfun_nonneg _))
  linarith only [young p q hr x,mul_le_mul_of_nonneg_left h (show 0 ≤ η*r by positivity)]

end FH.J30
#print axioms FH.J30.debt_le
