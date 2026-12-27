/-
FH.E9_RayInt. Assembling the radial estimate on a fixed-ratio annulus.
-/
import FH.E9_RayFour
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

def dev (U : Set V) (f : V → ℝ) (y : V) (t : ℝ) :=
  ∫ z in U, (f (ray y t z)-f y)^4

theorem ray_int (hf : Smooth f) (hy : y ∈ Qs R x) (ha : 0 < α)
    (hb : α ≤ β) (hc : β ≤ 1) :
    (∫ z in Qs R x, (f (ray y β z) - f (ray y α z))^4) ≤
      (12*R^2*β^2)^2 * ((α^3)⁻¹ * en₄ (Qs R x) (grad f)) := by
  have c := fourth_cont (grad_cont' hf)
  have g := ray_product c x y R α β
  have i := int_cont_box (((hf.continuous.comp (ray_cont y β)).sub
    (hf.continuous.comp (ray_cont y α))).pow 4) R x
  have d := setIntegral_mono_on i (g.integral_prod_left.const_mul ((12*R^2*β^2)^2))
    (meas_Qs R x) (fun z hz => ray_four hf hy hz ha.le hb)
  simp only [integral_const_mul, Function.uncurry_apply_pair] at d
  rw [integral_integral_swap g] at d
  refine d.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have e (K : ℝ) : (∫ _ in unitI, K) = K := by
    rw [setIntegral_const,show volume.real unitI = 1 by simp [unitI],one_smul]
  refine le_trans ?_ (e _).le
  refine setIntegral_mono_on g.integral_prod_right continuous_const.integrableOn_Icc
    measurableSet_Icc (fun t ht => ?_)
  obtain ⟨l,r⟩ := betweenR_range hb ht
  refine (ray_integral hy (ha.trans_le l) (r.trans hc) (int_cont_box c R x) (fourth_pos _)).trans ?_
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ ha.le l 3)) (en₄_nn _ _)

theorem four_add (a b : ℝ) : (a+b)^4 ≤ 8*(a^4 + b^4) := by
  have d : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) d 2, sq_nonneg (a^2-b^2)]

theorem ray_split (hf : Smooth f) (hy : y ∈ Qs R x) (ht : 0 < t) (h : t ≤ 1) :
    dev (Qs R x) f y t ≤ 4718592 * R^4 * en₄ (Qs R x) (grad f) * t +
      8 * dev (Qs R x) f y (t/16) := by
  have a := ray_int hf hy (show 0 < t/16 by positivity) (by linarith) h
  have c := hf.continuous.comp (ray_cont y (t/16))
  have i := int_cont_box (((hf.continuous.comp (ray_cont y t)).sub c).pow 4) R x
  have j := int_cont_box ((c.sub (continuous_const (y:=f y))).pow 4) R x
  have k := int_cont_box (((hf.continuous.comp (ray_cont y t)).sub
    (continuous_const (y:=f y))).pow 4) R x
  have e := integral_mono k ((i.add j).const_mul 8) (fun z => by
    exact (by simpa only [sub_add_sub_cancel] using
      four_add (f (ray y t z) - f (ray y (t/16) z)) (f (ray y (t/16) z) - f y)))
  rw [integral_const_mul,integral_add' i j,mul_add] at e
  refine e.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  field_simp
  ring

#print axioms ray_split
end FHE.Interior
