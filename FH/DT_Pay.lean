/-
The expected number of successful small-interval tests is bounded by a polynomial times their width.
-/
import FH.DT_Cover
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

namespace Alter
open Classical
variable {m n H : ℕ} {q C : ℝ} {g : Times n → ℝ≥0∞}

def coeff (H m n : ℕ) := 9 * (m:ℝ) * ((n:ℝ)+1) / seed H n ^ 2

theorem coeff_nn (H m n : ℕ) : 0 ≤ coeff H m n := by unfold coeff; positivity

theorem grid_bound (hm : 2 ≤ m) (hq : 0 < q) (q1 : q ≤ 1) :
    ((n:ℝ)+1)*(q / seed H n) + 2 * (N m q * (((n:ℝ)+1) * (2*q/seed H n)^2)) ≤ q * coeff H m n := by
  have d := seed_pos H n
  have d1 : seed H n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have e : (N m q : ℝ)*q ≤ m := by
    have v : (⌊(m:ℝ)/2/q⌋₊:ℝ)*q ≤ m/2 := (le_div_iff₀ hq).1 (Nat.floor_le (by positivity))
    unfold N; push_cast; linarith
  have v : seed H n + 8*(N m q*q) ≤ 9*m := by linarith
  unfold coeff
  field_simp
  linarith

theorem Stable.pay (hg : Stable C m g) (hC : 0 ≤ C) (ha : Amp C H)
    (hm : 2 ≤ m) (hq : 0 < q) (q1 : q ≤ 1) :
    (∫⁻ ts, g ts * pay m q ts) ≤ er (q * coeff H m n) * ∫⁻ ts, g ts := by
  let f (rev : Bool) (k : ℕ) (ts : Times n) :=
    g ts * HX.Sh.ind (2 ≤ (box rev (edge m q rev k) (2*q) ts).card)
  have ms : ∀ rev k, Measurable (f rev k) := fun rev k => hg.ms.mul (box_ms _ _ _ _)
  have h1 := hg.slab hC ha hq (rev := false) (a := 0) (by
    simp only [Fits,Bool.false_eq_true,if_false,zero_add]; exact ⟨le_rfl,by exact_mod_cast (by omega : 1 ≤ m)⟩)
    (show 1 ≤ 1 by norm_num)
  have h2 : ∀ rev k, k ∈ Finset.range (N m q) →
      (∫⁻ ts, f rev k ts) ≤ er (((n:ℝ)+1)*(2*q / seed H n)^2) * ∫⁻ ts, g ts :=
    fun rev k hk => hg.slab hC ha (by positivity) (edge_fits hm hq rev hk) (by norm_num)
  simp only [Alter.pay,mul_add,Finset.mul_sum]
  rw [lintegral_add_left (hg.ms.mul (box_ms _ _ _ _)),
      lintegral_finset_sum _ (fun rev _ => Finset.measurable_sum _ (fun k _ => ms rev k))]
  have d := seed_pos H n
  refine le_trans (b := er (((n:ℝ)+1)*(q / seed H n)^1) * (∫⁻ ts, g ts) +
    ∑ _rev : Bool, ∑ _k ∈ Finset.range (N m q), er (((n:ℝ)+1)*(2*q / seed H n)^2) * ∫⁻ ts, g ts) ?_ ?_
  · refine add_le_add h1 (Finset.sum_le_sum fun rev _ => ?_)
    rw [lintegral_finset_sum _ (fun k _ => ms rev k)]
    exact Finset.sum_le_sum (h2 rev)
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,nsmul_eq_mul,← mul_assoc (N m q : ℝ≥0∞),← mul_assoc,← add_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),pow_one]
    push_cast
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (grid_bound hm hq q1)) _

end Alter
end FH.DT
#print axioms FH.DT.Alter.Stable.pay
