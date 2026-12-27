/-
A per-tile inequality for a dyadic row. Linear and quadratic regimes are charged simultaneously.
-/
import FH.DT_Rows
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

def tr (P : Params) (Q : Box) (lam : Record) (T : Tile) :=
  T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2)
def fee (P : Params) (Q : Box) (lam : Record) (r H : ℝ) (T : Tile) :=
  (H+r/T.width Q) * tr P Q lam T
def excess (C : ℝ) (Q : Box) (lam : Record) (T : Tile) : ℝ :=
  max 0 (KP Q lam T - C*T.width Q ^ 2)
def pay (P : Params) (Q : Box) (lam : Record) (r H C : ℝ) : ℕ → Tile → ℝ
  | 0,T => fee P Q lam r H T + 2*r*excess C Q lam T
  | n+1,T => fee P Q lam r H T + split4 (pay P Q lam r H C n) T

def rest (r H C : ℝ) (n : ℕ) (v : ℝ) := r^2*v/H*n + 2*r*C*v^2/2^n
theorem rest_kids (r H C : ℝ) (n : ℕ) (v : ℝ) :
    rest r H C (n+1) v = 2 * (r^2*(v/2)/H) + 2 * rest r H C n (v/2) := by
  unfold rest; rw [pow_succ]; push_cast; ring

theorem fee_nn (hq : 0 < Q.s) (hr : 0 ≤ r) (hh : 0 < H) (P : Params) (lam : Record) (T : Tile) :
    0 ≤ fee P Q lam r H T := by
  unfold fee tr hfun Tile.width
  positivity

theorem pay_nn (hq : 0 < Q.s) (hr : 0 ≤ r) (hh : 0 < H) (P : Params) (lam : Record) (C : ℝ) :
    ∀ n T, 0 ≤ pay P Q lam r H C n T := by
  intro n
  induction n with
  | zero =>
    exact fun T => add_nonneg (fee_nn hq hr hh _ _ _)
      (mul_nonneg (by positivity) (le_max_left _ _))
  | succ n ih =>
    exact fun T => add_nonneg (fee_nn hq hr hh _ _ _) (split4_nn ih T)

theorem fee_pay (hq : 0 < Q.s) (hr : 0 ≤ r) (hh : 0 < H) (P : Params) (lam : Record)
    (C : ℝ) (n : ℕ) (T : Tile) :
    fee P Q lam r H T ≤ pay P Q lam r H C n T := by
  cases n
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (le_max_left _ _))
  · exact le_add_of_nonneg_right (split4_nn (pay_nn hq hr hh _ _ _ _) _)

theorem fee_bound {v : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (hh : 0 < H) (F : ℝ) :
    r*|F| ≤ r^2*v/H + (H+r/v) * (v^3*hfun (F/v^2)) := by
  unfold hfun
  rcases le_total ((F/v^2)^2) |F/v^2| with h|h
  · rw [min_eq_left h]
    refine le_trans (b := r^2*v/H + H*(v^3*(F/v^2)^2)) ?_
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
    rw [← sq_abs (F/v^2),abs_div,abs_of_pos (by positivity : 0 < v^2)]
    field_simp
    nlinarith [sq_nonneg (H*|F|-r*v),mul_nonneg hr (mul_nonneg hv.le (mul_nonneg hh.le (abs_nonneg F)))]
  · rw [min_eq_right h]
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hh.le) (by positivity)))
    rw [abs_div,abs_of_pos (by positivity : 0 < v^2)]
    exact le_of_eq (by field_simp)

theorem flat_pay (hq : 0 < Q.s) (hr : 0 ≤ r) (hh : 0 < H)
    (hf : T.f.temporal = false) (a : Flat Q lam p T) (P : Params) (C : ℝ) (n : ℕ) :
    r * |seg Q lam p T| ≤ r^2*T.width Q/H + pay P Q lam r H C n T :=
  (mul_le_mul_of_nonneg_left (flat_le P hf a) hr).trans ((fee_bound (v := T.width Q)
    (by unfold Tile.width; positivity) hr hh _).trans (add_le_add le_rfl (fee_pay hq hr hh P lam C n T)))
end Rows
end FH.DT
#print axioms FH.DT.Rows.flat_pay
