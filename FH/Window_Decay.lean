/-
Keep the full 200 powers of decay when comparing the two ensembles.
After the twelfth moment there are 179 inverse powers left to spend.
-/
import FH.Plus_Torus
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}

theorem at_index (hc : c.Ok) (h1 : 1 ≤ R₀) (i : ℕ) :
    (xj c R₀ i * c.Rj R₀ i ^ 12) * R₀ ^ 178 ≤ c.C4 / R₀ * (1 / 4) ^ i := by
  have r := Rj0 hc h1 i
  have r1 := Rj1 hc h1 i
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have R0 : 0 < R₀ := by linarith
  calc
    _ = c.C4 * c.Rj R₀ i ^ 21 * Real.exp (-(c.lam R₀ i * 2 ^ i)) * R₀ ^ 178 := by
      unfold xj; ring
    _ ≤ c.C4 * c.Rj R₀ i ^ 21 * (1 / c.Rj R₀ i ^ 200) * c.Rj R₀ i ^ 178 := by
      gcongr
      · exact exp200 hc h1 i
      · exact Rj_ge0 hc h1 i
    _ = c.C4 * (1 / c.Rj R₀ i) := by field_simp
    _ ≤ c.C4 * (1 / (R₀ * 4 ^ i)) := by gcongr; exact Rj_ge hc h1 i
    _ = _ := by rw [one_div_pow]; field_simp

theorem full (hc : c.Ok) (h1 : 1 ≤ R₀) (j : ℕ) :
    ∑ i ∈ Finset.range j, xj c R₀ i * c.Rj R₀ i ^ 12 ≤ c.C4 / R₀ * 2 / R₀ ^ 178 := by
  have R0 : 0 < R₀ := by linarith
  have c4 : 0 ≤ c.C4 := by linarith [hc.pos.2.2.2.2]
  have g : ∑ i ∈ Finset.range j, (1 / 4 : ℝ) ^ i ≤ 2 := by
    refine (Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  apply (le_div_iff₀ (by positivity : 0 < R₀ ^ 178)).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => at_index hc h1 i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left g (by positivity)

theorem base (hc : c.Ok) (h1 : 1 ≤ R₀) (j : ℕ) :
    ∑ i ∈ Finset.range j, xj c R₀ i ≤ c.C4 / R₀ * 2 / R₀ ^ 178 :=
  (Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (xj0 hc h1 i)
    (one_le_pow₀ (Rj1 hc h1 i))).trans (full hc h1 j)
end FH.RiskH.Window
#print axioms FH.RiskH.Window.full
#print axioms FH.RiskH.Window.base
