/-
FH.E9_Reduce. Remove scalar normalization and transfer uniform interior growth to FHE.Gain.
-/
import FH.E9_Normal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem normalize_law (hq : E1 q c C) :
    E1 (fun p => c⁻¹*q p) 1 (C/c) where
  pos := zero_lt_one
  conv := hq.conv.smul (inv_pos.mpr hq.pos).le
  lo p := by
    rw [one_mul,le_inv_mul_iff₀ hq.pos]
    exact hq.lo p
  hi p := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq.hi p) (inv_pos.mpr hq.pos).le

theorem div_scale (h : DivFree U J) (k : ℝ) : DivFree U (fun x => k • J x) := by
  intro φ hφ
  simp only [ip,dot_smul_left,integral_const_mul]
  exact mul_eq_zero_of_right _ (h φ hφ)

theorem en_scale (U : Set V) (J : V → V) (k : ℝ) :
    en U (fun x => k • J x) = k^2*en U J := by
  simp only [en,sq_smul,integral_const_mul]

theorem growth_suffices (h : ∀ C : ℝ, 1 ≤ C → ∃ K > 0, ∃ ε > 0, InteriorGrowth C K ε) :
    ∀ ω : ℝ, 1 ≤ ω → ∃ K > 0, ∃ ε > 0, Gain K ε ω := by
  intro ω ho
  obtain ⟨K,hk,ε,hε,H⟩ := h (ω+1) (by linarith)
  refine ⟨64*ω^2*K*(2*(ω+1)),by positivity,ε,hε,?_⟩
  intro q c C hq eq x R hr u P J hp hj hd ha s hs hR
  have q₁ := normalize_law hq
  rw [eq] at q₁
  have a : ∀ᵐ y ∂volume.restrict (Qs R x),
      Sub (fun p => c⁻¹*q p) (P y) (c⁻¹ • J y) := by
    filter_upwards [ha] with y hy z
    rw [dot_smul_left,←mul_add]
    exact mul_le_mul_of_nonneg_left (hy z) (inv_pos.mpr hq.pos).le
  have H' := normal H hk q₁ hr hp (hj.smul c⁻¹) (div_scale hd c⁻¹) a hs hR
  rw [en_scale,en_scale,mul_left_comm _ (c⁻¹^2)] at H'
  exact (mul_le_mul_iff_right₀ (pow_pos (inv_pos.mpr hq.pos) 2)).mp H'

#print axioms growth_suffices
end FHE.Interior
