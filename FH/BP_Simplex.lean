/-
FH.BP_Simplex. The ordered time integral in (B28) including all fixed cap times. This uses the first-coordinate integration from HX_WQ.
-/
import FH.BP_Ordered
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open FH.HX.Sh FH.HX.Ex

theorem mult_int (L : List ℝ) {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (b : ℝ) (n : ℕ) : ∀ a : ℝ, a < b → ∫⁻ ts in Sx a b n, mult q L a ts ≤ er (Real.exp (l * (b - a))) * er (scale q l L) ^ n := by
  induction n with
  | zero =>
    intro a hab
    refine (setLIntegral_le_lintegral _ _).trans ?_
    simp only [mult_zero, lintegral_const, pow_zero, mul_one, one_mul]
    rw [volume_pi, Measure.pi_of_empty]; simp only [measure_univ]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by have := sub_pos.2 hab; positivity))
  | succ n ih =>
    intro a hab
    have mG : Measurable fun ts : Fin (n + 1) → ℝ => mult q L a ts := by
      have h0 : Measurable fun ts : Fin (n + 1) → ℝ => (a, ts) := measurable_const.prodMk measurable_id
      exact (mult_ms q L (n + 1)).comp h0
    rw [← lintegral_indicator (Sx_meas _ _ _), cons_int _ (mG.indicator (Sx_meas _ _ _))]
    have h1 : ∀ x (r : Fin n → ℝ), (Sx a b (n + 1)).indicator (fun ts => mult q L a ts) (Fin.cons x r) ≤ (Set.Ioo a b).indicator (fun x => factor q L a x * (Sx x b n).indicator (fun r => mult q L x r) r) x := fun x r => by
      by_cases h : (Fin.cons x r : Fin (n + 1) → ℝ) ∈ Sx a b (n + 1)
      · have hx : x ∈ Set.Ioo a b := by have := h.2 0; simpa using this
        have hr : r ∈ Sx x b n := ⟨fun i j hij => by have := h.1 (Fin.succ_lt_succ_iff.2 hij); simpa using this, fun i => ⟨by have := h.1 (Fin.succ_pos i); simpa using this, by have := (h.2 i.succ).2; simpa using this⟩⟩
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hx, Set.indicator_of_mem hr, mult_succ]
        simp
      · rw [Set.indicator_of_notMem h]; exact zero_le _
    refine (lintegral_mono fun x => lintegral_mono fun r => h1 x r).trans ?_
    have h2 : ∀ x, ∫⁻ r : Fin n → ℝ, (Set.Ioo a b).indicator (fun x => factor q L a x * (Sx x b n).indicator (fun r => mult q L x r) r) x ≤ (Set.Ioo a b).indicator (fun x => er (Real.exp (l * (b - a))) * er (scale q l L) ^ n * (er (Real.exp (-(l * (x - a)))) * factor q L a x)) x := fun x => by
      by_cases hx : x ∈ Set.Ioo a b
      · simp only [Set.indicator_of_mem hx]
        rw [lintegral_const_mul' _ _ (show factor q L a x ≠ ⊤ from E_ne _), lintegral_indicator (Sx_meas _ _ _)]
        refine (mul_le_mul_left' (ih x hx.2) _).trans (le_of_eq ?_)
        rw [show l * (b - x) = l * (b - a) + -(l * (x - a)) by ring, Real.exp_add, show er (Real.exp (l * (b - a)) * Real.exp (-(l * (x - a)))) = er (Real.exp (l * (b - a))) * er (Real.exp (-(l * (x - a)))) from ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      · simp only [Set.indicator_of_notMem hx, lintegral_zero, le_refl]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)), pow_succ, ← mul_assoc]
    exact mul_le_mul_left' (damped hq hl hab L) _

theorem mult_simplex (L : List ℝ) {q l : ℝ} (hq : 0 < q) (hl : 0 < l) (Q : Box) (n : ℕ) :
    (∫⁻ ts in simplex Q n, mult q L Q.t0 ts) ≤ E (l * Q.len) * er (scale q l L) ^ n := by
  have eq : Q.t1 - Q.t0 = Q.len := by unfold Box.t1;ring
  have e := mult_int L hq hl Q.t1 n Q.t0 (sub_pos.mp (eq.symm ▸ Q.hlen))
  rw [eq] at e
  exact e

#print axioms mult_simplex
end FH.BP
