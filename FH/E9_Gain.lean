/-
FH.E9_Gain. A uniform positive gain for the original weak divergence-free flux, with no smoothness or strict convexity assumption on the original integrand.
-/
import FH.E9_Power
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

theorem growth (C : ℝ) (hc : 1 ≤ C) : ∃ B > 0, ∃ ε > 0, InteriorGrowth C B ε := by
  obtain ⟨K,hk,p⟩ := uniform_profile
  have k : Profiles K := ⟨hk,p⟩
  let H := max 1 (reverseC C K)
  let B := gainFactor H (osc₄ C K)
  have hb : 0 ≤ B := Real.sqrt_nonneg _
  have d := osc₄_pos (zero_lt_one.trans_le hc) hk
  obtain ⟨ε,he,q⟩ := good_exponent H
  let D := max (B*2^(2+ε)) (128^(2+ε))
  have hd : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨D,hd,ε,he,?_⟩
  intro F A t L a x R hr u P sol s hs hsr
  have n := en_nn (Qs R x) P
  by_cases g : 0 < en (Qs s x) P
  · by_cases v : 64*s ≤ R/2
    · obtain ⟨b,w,i,j,m⟩ := interior_box a sol hr k
      obtain ⟨N,o,f⟩ := pack hs v k a i j m g
      have z := packed_growth b f d hs v he q
      have e := en_mono sol.weak.gr (box_sub (half_le_self hr.le) x)
      have t : s/(R/2) = 2*(s/R) := by ring
      change en (Qs s x) P ≤ B*(s/(R/2))^(2+ε)*en (Qs (R/2) x) P at z
      rw [t,Real.mul_rpow (by norm_num) (by positivity),←mul_assoc] at z
      exact z.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) e (en_nn _ _) (by positivity))
    · apply (en_mono sol.weak.gr (box_sub hsr x)).trans
      refine le_mul_of_one_le_left n (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (by positivity : 0 ≤ (s/R)^(2+ε))))
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.one_le_rpow ?_ (by positivity)
      rw [←mul_div_assoc,one_le_div hr]
      linarith
  · exact (not_lt.mp g).trans (by positivity)

theorem gain : ∀ ω : ℝ, 1 ≤ ω → ∃ K > 0, ∃ ε > 0, Gain K ε ω :=
  growth_suffices growth

#print axioms growth
#print axioms gain
end FHE.Interior
