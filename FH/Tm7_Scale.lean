/-
FH.Tm7_Scale. Keep one price fixed before the rate, field and side are chosen, using the actual rounding tolerance of a cube.
-/
import FH.Tm7_Sum
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
def ratio (τ : ℝ) := massC (Real.exp 1 * τ) 49 + 1056 * (Real.exp 1 * τ) + 3

def price (A τ r : ℝ) := 2 * |A| * (3:ℝ)^r + ratio τ * (131 * 131 * 3)

theorem ratio_pos (h : 0 < t) : 0 < ratio t := by unfold ratio massC;positivity

theorem price_pos (A r : ℝ) (h : 0 < t) : 0 < price A t r := by
  have := ratio_pos h
  unfold price;positivity

theorem vol {r : ℝ} (h : Q.IsCube) (hD : 1 ≤ D) (hQ : Q.s ≤ 3*D) (hr : 3 ≤ r) :
    Q.vol ≤ (131*131*3) * D ^ r := by
  have u := (abs_le.mp h.2.2.1).2
  norm_num [b₀] at u
  have a : (Q.L1:ℝ) ≤ 131 * D := by linarith
  have b : (Q.L2:ℝ) ≤ 131 * D := by rwa [← h.2.1]
  have v : 0 < D := by linarith
  have s := Q.hlen
  calc
    _ ≤ (131*D)*(131*D)*(3*D) := by unfold Box.vol;gcongr;exact h.2.2.2.le.trans hQ
    _ = (131*131*3) * D ^ (3:ℝ) := by norm_num;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hD hr) (by norm_num)

theorem released {r : ℝ} (h : Q.IsCube) (hD : 1 ≤ D) (hQ : Q.s ≤ 3*D) (hr : 3 ≤ r)
    (A : ℝ) (P : Params) :
    2 * (A * Q.s ^ r) + limit (boosted P) 49 Q + 3 * Q.vol ≤ price A P.τ r * D ^ r := by
  have a := mul_le_mul_of_nonneg_left (vol h hD hQ hr) (ratio_pos P.hτ).le
  have z : 0 < Q.s := h.2.2.2 ▸ Q.hlen
  have y : 0 < D := by linarith
  have x := mul_le_mul (le_abs_self A) (Real.rpow_le_rpow z.le hQ (show 0 ≤ r by linarith))
    (by positivity) (abs_nonneg _)
  rw [Real.mul_rpow (by norm_num) y.le] at x
  unfold price limit
  simp only [boosted]
  unfold ratio at a ⊢
  linarith only [x,a]

#print axioms released
end FH.Tm7
