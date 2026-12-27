/-
FH.E9_Ray. Dilations inside a cube based at any interior point.
-/
import FH.E9_Embedding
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

def ray (y : V) (t : ℝ) (z : V) : V := y + t • (z-y)

theorem ray_mem (hy : y ∈ Qs R x) (hz : z ∈ Qs R x) (ht : 0 ≤ t) (h : t ≤ 1) :
    ray y t z ∈ Qs R x := by
  rw [box_ball] at *
  have e : ray y t z = (1-t) • y + t • z := by
    rw [ray,smul_sub,sub_smul,one_smul];abel
  rw [e]
  exact convex_ball x R hy hz (sub_nonneg.mpr h) ht (by ring)

theorem ray_near (hy : y ∈ Qs R x) (hz : z ∈ Qs R x) : ‖z-y‖ ≤ 2*R := by
  rw [←dist_eq_norm]
  have b := box_mem.mp hy
  rw [dist_comm] at b
  linarith only [dist_triangle z x y,b,box_mem.mp hz]

theorem ray_cont (y : V) (t : ℝ) : Continuous (ray y t) :=
  continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))

open scoped Pointwise in
theorem smul_box (ht : 0 < t) (R : ℝ) (x : V) :
    t • Qs R x = Qs (t*R) (t • x) := by
  have a (y : V) : t • y ∈ Qs (t*R) (t • x) ↔ y ∈ Qs R x := by
    rw [box_mem,box_mem,dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,mul_lt_mul_iff_right₀ ht]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (a z).mpr hz
  · intro hy
    refine ⟨t⁻¹ • y,(a _).mp ?_,smul_inv_smul₀ ht.ne' _⟩
    rwa [smul_inv_smul₀ ht.ne']

theorem ray_change (ht : 0 < t) (x y : V) (R : ℝ) (f : V → ℝ) :
    (∫ z in Qs R x, f (ray y t z)) =
      (t^3)⁻¹ * (∫ z in Qs (t*R) (ray y t x), f z) := by
  have d : Module.finrank ℝ V = 3 := by simp [V]
  have e := translate_int (fun z => f (ray y t z)) (x-y) y R
  rw [sub_add_cancel] at e
  simp only [ray,add_sub_cancel_right,add_comm y] at e
  simp only [ray,add_comm y]
  rw [←e,Measure.setIntegral_comp_smul volume (fun z => f (z+y))
    _ ht.ne',smul_box ht,d,abs_of_pos (by positivity),smul_eq_mul,translate_int]

theorem ray_integral (hy : y ∈ Qs R x) (ht : 0 < t) (h : t ≤ 1)
    (i : IntegrableOn f (Qs R x)) (hn : ∀ z, 0 ≤ f z) :
    (∫ z in Qs R x, f (ray y t z)) ≤ (t^3)⁻¹ * (∫ z in Qs R x, f z) := by
  rw [ray_change ht]
  have sub : Qs (t*R) (ray y t x) ⊆ Qs R x := by
    apply box_in
    have e : ray y t x - x = (1-t) • (y-x) := by
      rw [ray,sub_smul,one_smul,smul_sub,smul_sub];abel
    rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h),
      ← dist_eq_norm]
    linarith only [mul_le_mul_of_nonneg_left (box_mem.mp hy).le (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set i (Eventually.of_forall hn)
    sub.eventuallyLE) (by positivity)

#print axioms ray_integral
end FHE.Interior
