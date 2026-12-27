/-
Generation-wise estimates for the second difference in C.12(a).
A crude fibre count costs twelve powers of the mesh side, still
absorbed by the 200 powers in the bound on the activity.
-/
import FH.E8_Diff
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E8
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17

def A2 (c : Cst) := 16 / c.cs ^ 2 * (4 * (211 * c.ϱ)^12 * c.C4)

theorem A2pos {c : Cst} (hc : c.Ok) : 0 < A2 c := by
  have := hc.pos.2.2.2.2
  have := hc.s.1
  have := hc.r.1
  unfold A2; positivity

set_option maxHeartbeats 800000 in
theorem inc_num {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (i : ℕ)
    {n : ℕ} (hn : 1 + (n:ℝ) ≤ 211 * c.ϱ * c.Rj R₀ i)
    {ε : ℝ} (hε : 0 < ε) (hR : 2 * A2 c / ε ≤ R₀) {b : ℝ} :
    16 / c.del R₀ (i+1)^2 * b^2 *
       (4 * (1 + (n:ℝ)) ^ 12 * (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i)))) ≤
      ε / 2 * (1/2)^i * b^2 := by
  have r1 := FH.R6.Rj1 hc h1 i
  have r0 : 0 < c.Rj R₀ i := by linarith
  have R0 : 0 < R₀ := by linarith
  have c4 := hc.pos.2.2.2.2
  have cs := hc.s.1
  have ϱ2 : 2 ≤ c.ϱ := by linarith [hc.r.1]
  have e := FH.R6.exp200 hc h1 i
  have A0 := A2pos hc
  have rr : R₀ * 2 ^ i ≤ c.Rj R₀ i := by
    unfold Cst.Rj; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ϱ2 i) R0.le
  have ed : c.del R₀ (i + 1) = c.cs / c.Rj R₀ i ^ 10 := rfl
  have a : A2 c / R₀ ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at hR
    rw [div_le_iff₀ R0]; linarith
  rw [ed]
  calc
    _ ≤ 16 / (c.cs / c.Rj R₀ i ^ 10)^2 * b^2 *
        (4 * (211 * c.ϱ * c.Rj R₀ i)^12 * (c.C4 * c.Rj R₀ i ^9 * (1 / c.Rj R₀ i^200))) := by gcongr
    _ = A2 c * (1 / c.Rj R₀ i ^159) * b^2 := by unfold A2; field_simp
    _ ≤ A2 c * (1 / (R₀ * 2 ^ i)) * b^2 := by
      have t := rr.trans (le_self_pow₀ r1 (by norm_num : (159:ℕ) ≠ 0))
      gcongr
    _ = A2 c / R₀ * (1/2)^i * b^2 := by rw [one_div_pow]; field_simp
    _ ≤ _ := by gcongr

theorem cx_pm (y h : FHG.Fld) :
    FH.W.cx (y.add h 1) = FH.W.cx y + FH.W.cx h ∧
      FH.W.cx (y.add h (-1)) = FH.W.cx y - FH.W.cx h := by
  constructor <;> ext i <;> fin_cases i <;> simp [FH.W.cx,FHG.Fld.add,sub_eq_add_neg]

end FH.E8
#print axioms FH.E8.inc_num
#print axioms FH.E8.cx_pm
