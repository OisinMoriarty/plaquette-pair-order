/-
FH.Tm7_Reflect. A direct two-field comparison. The same slope term occurs on both sides.
-/
import FH.Tm7_Skew
import FH.Tm7_Reverse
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
theorem attach (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Ψ : History → ℝ)
    (Q : Box) (w v : Word) (pres : List Timed) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w v pres ts ev =
    weight P g b 0 Q w v pres ts ev * E (Ψ ⟨w,allActs pres ts ev⟩) := by
  unfold weight E
  dsimp only
  split
  · rw [Pi.zero_apply,add_zero,Real.exp_add,← mul_assoc,
      mul_comm _ (Real.exp (Ψ _)),ENNReal.ofReal_mul (by positivity),mul_comm]
  simp

theorem plus (h : |y.s| ≤ 1/4) (a : ∀ x, -C ≤ Ψ x)
    (P : Params) (g : ℝ) (Q : Box) (w v : Word) (pres : List Timed)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    E (-(n:ℝ)) * weight P g y.vec 0 Q w v pres ts ev ≤
    E C * (weight P g y.vec Ψ Q w v pres ts ev * FHG.skewF y ⟨n,ts,ev⟩) := by
  by_cases p : weight P g y.vec 0 Q w v pres ts ev = 0
  · rw [p,mul_zero];exact zero_le _
  have k := skew h (Q:=Q) (Fin.weight_ne p).1 ts
  have e : (1 : ℝ≥0∞) ≤ E C * E (Ψ ⟨w,allActs pres ts ev⟩) := by
    rw [← BP.E_add,← E_zero]
    exact E_le (by linarith [a ⟨w,allActs pres ts ev⟩])
  rw [attach P g y.vec Ψ]
  exact (mul_le_mul' k (le_mul_of_one_le_left (zero_le _) e)).trans_eq (by ring)

theorem reflect (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Q : Box) (w v : Word) (pres : List Timed)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (t : ℝ) :
    E t * weight P g 0 0 Q w v pres ts ev + E t * weight P g 0 0 Q w v pres ts ev ≤
      E (-(n:ℝ)) * weight P g b 0 Q w v pres ts ev +
      E (t+t) * (E n * weight P g (-b) 0 Q w v pres ts ev) := by
  have s := mul_le_mul_left' (BP.reflect_le P g b 0 Q w v pres ts ev (t+n)) (E (-(n:ℝ)))
  rw [mul_add,mul_add,← mul_assoc,← BP.E_add,show -(n:ℝ)+(t+n) = t by ring] at s
  rw [← mul_assoc (E (-(n:ℝ))) (E (t+n+(t+n))),← BP.E_add,
    show -(n:ℝ)+(t+n+(t+n)) = t+t+n by ring,BP.E_add (t+t),mul_assoc] at s
  exact s

#print axioms plus
#print axioms reflect
end FH.Tm7
