/- Control of the normalized slab volume by the nominal square tile. -/
import FH.J26_Box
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


lemma product {x y : ℝ} (hr : 0 ≤ r) (hu : r ≤ d)
    (a : |x-r| ≤ 512) (b : |y-r| ≤ 512)
    (h : 0 ≤ y) (f : y ≤ 2*r) : |x*y-r^2| ≤ 1536*d := by
  rw [show x*y-r^2 = (x-r)*y + r*(y-r) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg h]
  linarith [mul_le_mul_of_nonneg_right a h,mul_le_mul_of_nonneg_left b hr]

lemma cubic {x y u : ℝ} (hn : (n:ℝ)+1 ≤ r) (hu : r ≤ d) (p : 0 ≤ u) (q : u ≤ 1)
    (a : |x-r| ≤ 512) (b : |y-r| ≤ 512)
    (f : r/2 ≤ y ∧ y ≤ 2*r) :
    |((n:ℝ)+u)*x*y - n*r^2| ≤ 2000*d^2 := by
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have rp : 0 ≤ r := by linarith
  have up : (n:ℝ)+u ≤ d := by linarith
  have c := product rp hu a b (by linarith) f.2
  rw [show ((n:ℝ)+u)*x*y - n*r^2 = ((n:ℝ)+u)*(x*y-r^2)+u*r^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (add_nonneg n0 p),abs_of_nonneg (mul_nonneg p (sq_nonneg _))]
  have dp := rp.trans hu
  nlinarith [mul_le_mul up c (abs_nonneg _) dp, mul_le_mul q
    (pow_le_pow_left₀ rp hu 2) (sq_nonneg _) zero_le_one,sq_nonneg d]

end FH.J27
#print axioms FH.J27.cubic
