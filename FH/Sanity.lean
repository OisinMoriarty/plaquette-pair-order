/- FH.Sanity: the definitions do what the text says. All proved. -/
import FH.Potential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
namespace FH
open Letter
/-- An ordinary move keeps the total count and parity, and carries exactly one unit of count. -/
theorem ordMove_conserves (a b a' b' : Letter) (h : ordMove a b a' b' = true) :
    a'.n + b'.n = a.n + b.n ∧ a'.par + b'.par = a.par + b.par ∧ (a'.n - a.n = 1 ∨ a'.n - a.n = -1) := by
  revert h; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
theorem ordMove_symm (a b a' b' : Letter) : ordMove a b a' b' = ordMove a' b' a b := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide
/-- A pin changes the count by one and keeps the parity. -/
theorem pinMove_spec (a a' : Letter) (h : pinMove a a' = true) :
    (a'.n - a.n = 1 ∨ a'.n - a.n = -1) ∧ a'.par = a.par := by
  revert h; cases a <;> cases a' <;> decide
set_option maxRecDepth 20000 in
/-- B.D2 has 16 directed moves: 8 exchanges of a blank with a single, 4 from `ed`,`de` to pairs, 4 back. -/
theorem ordMove_card : (([e,d,c,s].flatMap fun a => [e,d,c,s].flatMap fun b => [e,d,c,s].flatMap fun a' =>
    [e,d,c,s].map fun b' => ordMove a b a' b').count true) = 16 := by decide
/-- At most two moves leave a pair of letters. -/
theorem ordMove_out (a b : Letter) : (([e,d,c,s].flatMap fun a' => [e,d,c,s].map fun b' =>
    ordMove a b a' b').count true) ≤ 2 := by cases a <;> cases b <;> decide
theorem count_bounds (R : Finset Site) (w : Word) : 0 ≤ count R w ∧ count R w ≤ 2 * R.card := by
  constructor
  · exact Finset.sum_nonneg fun x _ => by cases w x <;> decide
  · have := Finset.sum_le_card_nsmul R (fun x => (w x).n) 2 fun x _ => by
      show (w x).n ≤ 2
      cases w x <;> decide
    simpa [count, mul_comm] using this
theorem gOf_top : gOf ⊤ = 0 := by simp [gOf]
/-- at infinite price `a_s = s^{-γ}` (B.D7) -/
theorem amp_top (P : Params) (hp : 0 < P.p₁) (s : ℝ) (hs : 0 < s) : amp P ⊤ s = s ^ (-P.γ) := by
  have h : ((⊤ : ENNReal) ^ (-P.p₁)).toReal = 0 := by rw [ENNReal.top_rpow_of_neg (by linarith)]; rfl
  have h2 := Real.rpow_nonneg hs.le (-P.θ₁)
  have h3 := Real.rpow_nonneg hs.le (-P.γ)
  simp [amp, h, min_eq_right h2, max_eq_left h3]
#print axioms ordMove_conserves
#print axioms count_bounds
end FH
