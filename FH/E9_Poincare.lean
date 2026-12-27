/-
FH.E9_Poincare. An elementary compact-support Poincare estimate with an arbitrary finite radius.
-/
import FH.E9_Test
import FH.E9_Complete
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem coord_sq (x : V) (i : Fin 3) : (x i)^2 ≤ sq x :=
  Finset.single_le_sum (f:=fun j => x j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem box_bound (x : V) {R : ℝ} (z : V) (hz : z ∈ Qs R x) :
    |z 0| ≤ |x 0| + R :=
  by
    have h := abs_add_le (z 0 - x 0) (x 0)
    rw [sub_add_cancel] at h
    linarith [hz 0]

theorem zero_poincare (hU : MeasurableSet U) (h : Test U f) (hb : ∀ z ∈ U, |z 0| ≤ R) (hr : 0 ≤ R) :
    Real.sqrt (∫ x in U, (f x)^2) ≤ (2*R)*Real.sqrt (en U (grad f)) := by
  have g : Smooth (fun x : V => x 0) := contDiff_apply ℝ ℝ 0
  let a := fun x : V => f x * x 0
  have ha : Test U a := h.prod g
  have e₁ := h.weak₂.weak a ha 0
  have e₂ := h.fun₂.pair (ha.gr₂.comp 0)
  have e₃ := (h.gr₂.comp 0).pair ha.fun₂
  have k : ∫ x in U, (f x)^2 ≤ ∫ x in U,
      (4 * R^2 * sq (grad f x) + 2 * (f x * grad a x 0) + 2 * (grad f x 0 * a x)) := by
    have m := ((h.gr₂.isq.const_mul (4*R^2)).add (e₂.const_mul 2)).add (e₃.const_mul 2)
    refine integral_mono_ae h.fun₂.isq m ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    have hv := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hb x hx)
    rw [sq_abs] at hv
    have lim := mul_le_mul hv (coord_sq (grad f x) 0) (sq_nonneg _) (sq_nonneg _)
    unfold a
    rw [grad_prod h.1 g,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,grad_proj]
    simp only [smul_eq_mul]
    linarith only [lim,sq_nonneg (f x + 2 * x 0 * grad f x 0)]
  have hsum : IntegrableOn (fun x => 4*R^2*sq (grad f x)+2*(f x*grad a x 0)) U :=
    (h.gr₂.isq.const_mul _).add (e₂.const_mul _)
  rw [integral_add hsum (e₃.const_mul _),
    integral_add (h.gr₂.isq.const_mul _) (e₂.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,e₁] at k
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (en_nn _ _)]
  unfold en
  linarith only [k]

#print axioms zero_poincare
end FHE.Interior
