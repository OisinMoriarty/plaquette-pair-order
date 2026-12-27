/-
FH.E9_OneLevel. Exchange between fourth moments, quadratic energy and volume on one selected cube.
-/
import FH.E9_Threshold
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

namespace SelectedRadius
variable (w₁ : SelectedRadius R P K y s)
include w₁

theorem inside (h : dist y x ≤ R/8) : Qs (8*s) y ⊆ Qs (R/2) x :=
  box_in (by linarith only [w₁.small,h,w₁.pos])

theorem inner (h : dist y x ≤ R/8) : Qs (2*s) y ⊆ Qs (R/2) x :=
  box_in (by linarith only [w₁.small,h,w₁.pos])

theorem work (b : Bounds R x C P) (d : dist y x ≤ R/8) :
    K*s^3 ≤ C * en (Qs (2*s) y) P := by
  have hc := b.cost
  have g := w₁.pos
  have v := (w₁.inner d).trans (box_sub (half_le_self b.pos.le) _)
  have a := w₁.lower.trans (b.rev g v)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at a
  have p := en_nn (Qs (2*s) y) P
  have c := zero_lt_one.trans_le hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow C]
  nlinarith only [a,mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith)
    (sq_nonneg (en (Qs (2*s) y) P))]

theorem first (b : Bounds R x C P) (d : dist y x ≤ R/8) (h : 0 ≤ K) :
    en₄ (Qs (8*s) y) P ≤ (512*C*K) * en (Qs (2*s) y) P := by
  linarith only [w₁.upper,mul_le_mul_of_nonneg_left (w₁.work b d) h]

theorem second (b : Bounds R x C P) (d : dist y x ≤ R/8) :
    K^2*volume.real (Qs (8*s) y) ≤ 4096 * en₄ (Qs (2*s) y) P := by
  have g := w₁.pos
  have e := (w₁.inner d).trans (box_sub (half_le_self b.pos.le) _)
  have i := (b.second.mono e).mass (box_sub (by linarith : s ≤ 2*s) y)
  rw [box_vol y (by positivity)]
  linarith only [w₁.lower,i]

end SelectedRadius

theorem volume_cover (h : U ⊆ cubes o r₁ I) :
    volume.real U ≤ ∑ i ∈ I, volume.real (Qs (r₁ i) (o i)) := by
  have d := cover_le (f:=fun _ => (1:ℝ))
    (fun _ _ => integrableOn_const (box_fin _ _).ne) (fun _ => zero_le_one) h
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using d

#print axioms SelectedRadius.first
#print axioms SelectedRadius.second
end FHE.Interior
