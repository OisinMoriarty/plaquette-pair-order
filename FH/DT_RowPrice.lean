/-
Scalar price of each level of the spatial tree and of its excess term.
-/
import FH.DT_RowScale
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

variable {d A' C' : ℝ}

def spill (P : Params) (d A' : ℝ) (j : ℕ) :=
  d^(3*P.δ)*(rj d j/d)*A' + d^(2+5*P.σ)

def share (P : Params) (d A' : ℝ) (j : ℕ) :=
  rj d j/d*A' + d^2*(rj d j)^P.σ

theorem r_pos (a : Shape P d) (j : ℕ) : 0 < rj d j := by
  have := a.pos
  unfold rj
  positivity
theorem spill_nn (a : Shape P d) (hA : 0 ≤ A') (j : ℕ) : 0 ≤ spill P d A' j := by
  have := a.pos
  have := r_pos a j
  unfold spill
  positivity
theorem share_nn (a : Shape P d) (hA : 0 ≤ A') (j : ℕ) : 0 ≤ share P d A' j := by
  have := a.pos
  have := r_pos a j
  unfold share
  positivity

theorem at_level (a : Shape P d) (hA : 0 ≤ A') {i : ℕ} (hi : i ≤ depth P d j) :
    2^i * share P d A' (j+i) ≤ spill P d A' j := by
  have d0 := a.pos
  have s := a.σ
  have r := r_pos a j
  have x : (2:ℝ)^i ≤ d^(3*P.σ) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hi) (depth_cap a j)
  have y : rj d (j+i) ≤ d := div_le_self d0.le (one_le_pow₀ (by norm_num))
  unfold share spill
  rw [mul_add]
  refine add_le_add ?_ ?_
  · have p : 1 ≤ d^(3*P.δ) := Real.one_le_rpow a.one (by unfold Params.δ; positivity)
    refine le_trans (b:=1*(rj d j/d)*A') (le_of_eq ?_) (by gcongr)
    unfold rj
    rw [pow_add]
    field_simp
  · have v := r_pos a (j+i)
    calc
      _ ≤ d^(3*P.σ)*(d^2*d^P.σ) := by gcongr
      _ = d^(2+4*P.σ) := by rw [← Real.rpow_two,← Real.rpow_add d0,← Real.rpow_add d0]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le a.one (by linarith)

theorem price_tr (a : Shape P d) (hA : 0 ≤ A') (C : ℝ) {i : ℕ}
    (hi : i ≤ depth P d j) (h0 : 0 ≤ H) :
    (H+2^i)*(C*share P d A' (j+i)) ≤ (H+1)*|C| * spill P d A' j := by
  have y := share_nn a hA (j+i)
  have w : H+2^i ≤ (H+1)*2^i := by
    have p : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
    nlinarith
  calc
    _ ≤ ((H+1)*2^i)*(|C| * share P d A' (j+i)) := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) y)
        (by positivity)) (mul_le_mul_of_nonneg_right w (by positivity))
    _ = (H+1)*|C| * (2^i*share P d A' (j+i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (at_level a hA hi) (by positivity)

theorem price_ex (a : Shape P d) (hA : 0 ≤ A') (C : ℝ) (j : ℕ) :
    2*rj d j*((b₀:ℝ)/d*6)*(C*d^(2*P.δ)*A') ≤ 12*b₀*|C| * spill P d A' j := by
  have d0 := a.pos
  have s := a.σ
  have r := r_pos a j
  calc
    _ = 12*b₀*C*(d^(2*P.δ)*(rj d j/d)*A') := by ring
    _ ≤ 12*b₀*|C| * (d^(2*P.δ)*(rj d j/d)*A') := by gcongr; exact le_abs_self _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg ?_ (by positivity)) (by positivity)
      have k : d^(2*P.δ) ≤ d^(3*P.δ) :=
        Real.rpow_le_rpow_of_exponent_le a.one (by unfold Params.δ; linarith)
      gcongr

theorem lpos : 0 < L := by
  unfold L
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  positivity

def coef (h C C' : ℝ) := 6+(2/h)*(L*(4*L/h+1)*|C|+12*b₀*|C'|)
theorem coef_ge (a : Shape P d) (C C' : ℝ) : 6 ≤ coef P.h₀ C C' := by
  have h := a.h
  have l := lpos
  unfold coef
  exact le_add_of_nonneg_right (by positivity)

theorem price_all (a : Shape P d) (C C' : ℝ) (hj : j ≤ lastLevel P.B d)
    (hA : 0 ≤ A') :
    (2/P.h₀)*(((depth P d j:ℝ)+1)*((scale P (depth P d j)+1)*|C| * spill P d A' j) +
      12*b₀*|C'| * spill P d A' j) ≤ coef P.h₀ C C' * (1+Real.log d)^2 * spill P d A' j := by
  have h := a.h
  have l := lpos
  have p := levels a hj
  have q := Real.log_nonneg a.one
  have f := spill_nn a hA j
  have y : 1 ≤ (1+Real.log d)^2 := one_le_pow₀ (by linarith)
  have k : scale P (depth P d j)+1 ≤ (4*L/P.h₀+1)*(1+Real.log d) := by
    unfold scale
    have e := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p (show (0:ℝ) ≤ 4 by norm_num)) h.le
    exact (add_le_add e (show 1 ≤ 1+Real.log d by linarith)).trans_eq (by ring)
  calc
    _ ≤ (2/P.h₀)*(L*(1+Real.log d)*(((4*L/P.h₀+1)*(1+Real.log d))*|C| * spill P d A' j)+
        12*b₀*|C'| * spill P d A' j*(1+Real.log d)^2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_mul_of_one_le_right (by positivity) y)) (by positivity)
      have := scale_pos a (depth P d j)
      gcongr
    _ = (coef P.h₀ C C'-6)*(1+Real.log d)^2*spill P d A' j := by unfold coef; ring
    _ ≤ _ := by gcongr; linarith
end Rows
end FH.DT
#print axioms FH.DT.Rows.price_tr
#print axioms FH.DT.Rows.price_ex
#print axioms FH.DT.Rows.price_all

