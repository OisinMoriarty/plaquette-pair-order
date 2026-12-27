/- Charge per unit of tangential length for a thin side. -/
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


def fee (U a d σ N : ℝ) := 2*(1+U)*(a*N + d^σ/a)

lemma young (ha : 0 < a) (hu : a ≤ 1) (pr : 1 ≤ r) (x : ℝ) :
    |x| ≤ r^2*a + r^2/a*hfun (x/r^2) := by
  have hr : 0 < r := zero_lt_one.trans_le pr
  have h (u : ℝ) : |u| * a ≤ a^2 + hfun u := by
    rw [hfun,add_min]
    refine le_min ?_ ?_
    · nlinarith [sq_nonneg (a-|u|),sq_abs u]
    · nlinarith [abs_nonneg u]
  have y := mul_le_mul_of_nonneg_left (h (x/r^2)) (sq_nonneg r)
  rw [abs_div,abs_of_pos (sq_pos_of_pos hr),← mul_assoc,
    mul_div_cancel₀ _ (by positivity)] at y
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [add_mul,mul_right_comm (_/a),div_mul_cancel₀ _ ha.ne']
  linarith

end FH.J25
#print axioms FH.J25.young
