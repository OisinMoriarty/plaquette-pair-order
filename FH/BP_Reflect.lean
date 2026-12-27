/-
FH.BP_Reflect. Opposite tilts. The arithmetic mean inequality is used before integration.
-/
import FH.BP_Window
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

def E (x : ℝ) : ℝ≥0∞ := er (Real.exp x)

theorem E_add (x y : ℝ) : E (x+y) = E x * E y := by
  unfold E
  rw [Real.exp_add,ENNReal.ofReal_mul (by positivity)]

@[simp] theorem E_zero : E 0 = 1 := by simp [E]

theorem E_ne (x : ℝ) : E x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem E_le {x y : ℝ} (p : x ≤ y) : E x ≤ E y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr p)

theorem tilt_mean (x u v t : ℝ) :
    E t * E (x + v) + E t * E (x + v) ≤ E (x + u + v) + E (t+t) * E (x + -u + v) := by
  rw [← E_add,← E_add]
  unfold E
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have a : 1+1 ≤ Real.exp (u-t)+Real.exp (t-u) := by
    linarith [Real.add_one_le_exp (u-t),Real.add_one_le_exp (t-u)]
  have q := mul_le_mul_of_nonneg_left a (Real.exp_pos (t+(x+v))).le
  rw [mul_add,mul_one,mul_add,← Real.exp_add,← Real.exp_add] at q
  convert q using 1
  ring_nf

theorem reflect_le (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ)
    (Q : Box) (w w' : Word) (pres : List Timed) {n : ℕ} (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) (t : ℝ) :
    E t * weight P g 0 Ψ Q w w' pres ts ev + E t * weight P g 0 Ψ Q w w' pres ts ev ≤
      weight P g b Ψ Q w w' pres ts ev + E (t+t) * weight P g (-b) Ψ Q w w' pres ts ev := by
  unfold weight
  dsimp only
  split
  · simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,Pi.neg_apply,
      neg_mul,Finset.sum_neg_distrib]
    have e (A c : ℝ) : er (A * Real.exp c) = er A * E c := by
      unfold E
      rw [mul_comm,ENNReal.ofReal_mul (by positivity),mul_comm]
    simp only [e]
    rw [mul_left_comm (E t),mul_left_comm (E (t+t)),← mul_add (er _),← mul_add (er _)]
    exact mul_le_mul_left' (tilt_mean _ _ _ _) _
  · simp

#print axioms reflect_le
end FH.BP
