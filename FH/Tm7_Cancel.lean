/-
FH.Tm7_Cancel. Cancel only the finite priced error. No division by a kernel or activity is needed.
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

theorem cancel {x B : ℝ} {z Y r : ℝ≥0∞} (hr : r ≠ ⊤) (h : E x * r ≤ z)
    (u : ∀ t : ℝ, E t * z + E t * z ≤ E C * Y + (E (t+t) * r) * E B) :
    E (2*x-B-C) * r ≤ Y := by
  have k := mul_le_mul_left' h (E (x-B))
  have s := (add_le_add k k).trans (u (x-B))
  rw [← mul_assoc,← BP.E_add,show x-B+x = 2*x-B by ring,
    mul_right_comm (E (x-B+(x-B))) r,← BP.E_add,
    show x-B+(x-B)+B = 2*x-B by ring,add_comm (E C * Y)] at s
  have l := ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (E_ne _) hr) s
  have v := mul_le_mul_left' l (E (-C))
  rwa [← mul_assoc,← BP.E_add,← mul_assoc,← BP.E_add,neg_add_cancel,E_zero,one_mul,
    show -C+(2*x-B) = 2*x-B-C by ring] at v

theorem recover {x : ℝ} (p : |P.μ| ≤ 2) (d : |P.ν| ≤ 6) (hw : WellFormed Q lam)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) (hy : y.nm ≤ 1/4) (a : ∀ z, -C ≤ Ψ z)
    (h : E (-x) * net g Q lam ≤ bare P g Q lam) :
    E (-(2*x + limit (boosted P) 49 Q + C)) * net g Q lam ≤ actual P g y Ψ Q lam := by
  rw [show -(2*x + limit (boosted P) 49 Q + C) = 2*(-x)-limit (boosted P) 49 Q-C by ring]
  exact cancel (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h (sum p d hw hg hg1 hy a)

#print axioms recover
end FH.Tm7
