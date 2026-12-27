/-
Constant absorption for the grid-prefix and finest-interval estimates in H.10(d).
-/
import FH.D84C_Mesh
noncomputable section
namespace FH.HR.D84C
open FH.HI

/-- Apply all three bounds with the same spatial row. This uses the exact link
count for H.7 and the support size for the short-time contributions. -/
theorem costs {L : ℕ} [NeZero L] (w : Link L → ℝ) {S ρ η δ v : ℝ}
    (hS : 0 ≤ S) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hδ : 0 ≤ δ) (hv : 0 ≤ v)
    (hsmall : δ + v ≤ ((2 + ρ)^4)⁻¹) :
    η * (∑ i, |w i|)^2 ≤ 2 * ∑ i, w i^2 ∧
    (δ + v + η) * (∑ i, |w i|)^2 ≤ (S + 2) * ∑ i, w i^2 ∧
    (v * ∑ i, |w i|)^2 ≤ S * ∑ i, w i^2 := by
  have hr := link_residual w hη
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  have ht : 1 ≤ 2 + ρ := by linarith
  have hbase : ρ^2 ≤ (2 + ρ)^4 :=
    (pow_le_pow_left₀ hρ₀.le (by linarith : ρ ≤ 2 + ρ) 2).trans
      (pow_le_pow_right₀ ht (by norm_num))
  have hmax : δ + v ≤ 1 := hsmall.trans
    (inv_le_one_of_one_le₀ (one_le_pow₀ ht))
  have hsmall' : (δ + v) * ρ^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact hbase
  have hm : (δ + v) * (∑ i, |w i|)^2 ≤ S * ∑ i, w i^2 := by
    calc
      _ ≤ (δ + v) * (S * ρ^2 * ∑ i, w i^2) :=
        mul_le_mul_of_nonneg_left (sparse_sq w hw) (add_nonneg hδ hv)
      _ = (δ + v) * ρ^2 * (S * ∑ i, w i^2) := by ring
      _ ≤ S * ∑ i, w i^2 := mul_le_of_le_one_left (by positivity) hsmall'
  refine ⟨hr, ?_, ?_⟩
  · rw [add_mul (δ + v), add_mul S]
    exact add_le_add hm hr
  · rw [mul_pow]
    have hle : v ≤ δ + v := le_add_of_nonneg_left hδ
    have hv' : v^2 ≤ δ + v := by
      rw [pow_two]
      exact (mul_le_of_le_one_right hv (hle.trans hmax)).trans hle
    exact (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)).trans hm

/-- Exact substitution at the chosen depth. The law is needed only through
the stated residual and the application of H.9 at this mesh. -/
theorem mesh_costs {L : ℕ} [NeZero L] (w : Link L → ℝ) {S ρ η Cs cs νt δ₀ : ℝ} (R₀ : ℝ)
    (hS : 0 ≤ S) (hρ : 1 ≤ ρ)
    (hw : ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ S * ρ^2)
    (hη : η ≤ (Nn L ^ 40)⁻¹) (hC : 0 < Cs) (hc : 0 < cs) (hν : 0 < νt)
    (hν4 : νt ≤ 4) (h₀ : 0 ≤ δ₀) :
    let d := depth Cs cs νt ρ
    let δ := ((2:ℝ)^d)⁻¹
    let v := varpi Cs cs νt δ₀ R₀ δ
    δ ≤ 1/2 ∧ (d:ℝ) + 1 ≤ depthCost Cs cs νt * Real.log (2 + ρ) ^ (4 / νt) ∧
    η * (∑ i, |w i|)^2 ≤ 2 * ∑ i, w i^2 ∧
    (δ + v + η) * (∑ i, |w i|)^2 ≤ (S + 2) * ∑ i, w i^2 ∧
    (v * ∑ i, |w i|)^2 ≤ S * ∑ i, w i^2 := by
  obtain ⟨hhalf, hcost, hsmall⟩ := mesh_uniform hC hc hν hν4 hρ
  exact ⟨hhalf, hcost, costs w hS hρ hw hη (by positivity)
    (varpi_nonneg hC.le h₀ (by positivity)) (hsmall δ₀ R₀ _ (by positivity) le_rfl)⟩

#print axioms costs
#print axioms mesh_costs
end FH.HR.D84C
