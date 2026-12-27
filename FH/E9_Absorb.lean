/-
FH.E9_Absorb. Quartic coercivity after absorbing the mixed field term.
-/
import FH.E9_Balance8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

theorem Law.work_le (a : Law C F A t L) (p : V) : dot (A p) p ≤ 4*C*sq p := by
  refine (dot_le _ _).trans ?_
  rw [← nE_sq,pow_two,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (sub_bounds a.data (a.sub p)).2.2 (nE_nn _)

theorem Law.size_lo (a : Law C F A t L) (p : V) : sq p/4 ≤ sq (A p) := by
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (nE_nn p))
    (sub_bounds a.data (a.sub p)).2.1 2
  rw [mul_pow,nE_sq,nE_sq] at h
  linarith

theorem Law.room (h : Law C F A t L) (p : V) :
    sq p ^2 ≤ 8 * sq (A p) * dot (A p) p := by
  have e := mul_le_mul (h.size_lo p) (h.coercive p)
    (mul_nonneg (by norm_num) (sq_nn _)) (sq_nn _)
  linarith only [e]

theorem cross8 (hc : 0 < C) (χ w : ℝ) (v z : V) :
    -4*w*χ*dot v z ≤ (8*C)⁻¹*χ^2*sq z + 128*C*w^2*sq v := by
  have r := cross (by positivity : 0 < (8*C)⁻¹) (χ • z) ((-4*w) • v)
  rw [dot_smul_left,dot_smul,dot_comm z v,sq_smul,sq_smul,inv_inv] at r
  linarith only [r]

theorem Law.cross8 (h : Law C F A t L) (χ w : ℝ) (p v : V) :
    -4*w*χ*dot v (A p)*(2*dot (A p) p-F p) ≤
      (4*C)⁻¹*χ^2*sq (A p)*dot (A p) p + 1024*C^2*w^2*sq v*sq p := by
  have hc := h.data.Cpos
  have n := h.data.nn p
  have e := sub_bounds h.data (h.sub p)
  have l : 0 ≤ 2*dot (A p) p-F p := by linarith only [n,e.1]
  have u : 2*dot (A p) p-F p ≤ 2*dot (A p) p := by linarith only [n]
  refine (mul_le_mul (Interior.cross8 hc χ w v (A p)) u l
    (add_nonneg (mul_nonneg (by positivity) (sq_nn _))
      (mul_nonneg (by positivity) (sq_nn _)))).trans ?_
  have b := mul_le_mul_of_nonneg_left (h.work_le p)
    (mul_nonneg (by positivity : 0 ≤ 256*C*w^2) (sq_nn v))
  rw [show (8*C)⁻¹ = (4*C)⁻¹ / 2 by field_simp;norm_num]
  linarith only [b]

theorem Law.absorb (h : Law C F A t L) (χ w : ℝ) (p v : V) :
    (32*C)⁻¹*χ^2*sq p^2 ≤
      2*χ^2*(dot p (A p)*(dot p (A p)-F p)) +
      4*w*χ*dot v (A p)*(2*dot p (A p)-F p) + 1024*C^2*w^2*sq v*sq p := by
  have hc := h.data.Cpos
  have hn := (h.data.nn p).trans (sub_bounds h.data (h.sub p)).1
  have a := mul_le_mul_of_nonneg_left (h.dual p) (mul_nonneg (sq_nonneg χ) hn)
  have b := mul_le_mul_of_nonneg_left (h.room p) (by positivity : 0 ≤ (32*C)⁻¹*χ^2)
  rw [div_eq_mul_inv] at a
  rw [dot_comm p]
  have eq : (32*C)⁻¹ = (4*C)⁻¹/8 := by field_simp;norm_num
  rw [eq] at b ⊢
  linarith only [a,b,h.cross8 χ w p v]

#print axioms Law.absorb
end FHE.Interior
