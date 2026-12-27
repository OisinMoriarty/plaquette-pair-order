/-
FH.E9_RayFinal. A recursive inequality removes the smooth bound on the gradient.
-/
import FH.E9_RayInt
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

theorem ray_rough (hf : Smooth f) (hy : y ∈ Qs R x) :
    ∃ A : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → dev (Qs R x) f y t ≤ A*t := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    (fourth_cont (grad_cont' hf)).continuousOn
  refine ⟨volume.real (Qs R x) * (12*R^2)^2 * |M|,fun t ht h => ?_⟩
  have k := int_cont_box (((hf.continuous.comp (ray_cont y t)).sub
    (continuous_const (y:=f y))).pow 4) R x
  have b (z : V) (hz : z ∈ Qs R x) : (f (ray y t z)-f y)^4 ≤ (12*R^2*t^2)^2 * |M| := by
    have e := ray_four hf hy hz le_rfl ht.le
    rw [show ray y 0 z = y by simp [ray]] at e
    apply e.trans
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have c : Continuous fun r : ℝ => fourth (grad f) (ray y (betweenR 0 t r) z) :=
      (fourth_cont (grad_cont' hf)).comp
        (continuous_const.add ((continuous_const.add
          (continuous_id.mul continuous_const)).smul continuous_const))
    have i : (∫ _ in unitI, |M|) = |M| := by
      rw [setIntegral_const,show volume.real unitI = 1 by simp [unitI],one_smul]
    refine le_trans ?_ i.le
    refine setIntegral_mono_on c.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc fun r hr => ?_
    obtain ⟨l,u⟩ := betweenR_range ht.le hr
    have v := ray_mem hy hz l (u.trans h)
    rw [box_ball] at v
    exact (le_abs_self _).trans ((hM _ (Metric.ball_subset_closedBall v)).trans (le_abs_self _))
  have e := setIntegral_mono_on k (integrableOn_const (box_fin _ _).ne) (meas_Qs R x) b
  rw [setIntegral_const,smul_eq_mul] at e
  refine e.trans ?_
  calc
    _ = volume.real (Qs R x) * (12*R^2)^2 * |M| * t^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le h (by decide))
      (by positivity)

theorem ray_boot {g : ℝ → ℝ} (hc : 0 ≤ C)
    (a : ∃ A : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → g t ≤ A*t)
    (b : ∀ t : ℝ, 0 < t → t ≤ 1 → g t ≤ C*t + 8*g (t/16)) :
    g 1 ≤ 2*C := by
  obtain ⟨A,hA⟩ := a
  have e : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 → g t ≤ (2*C+(1/2)^n*A)*t := by
    intro n
    induction n with
    | zero =>
      intro t ht h
      rw [pow_zero,one_mul]
      exact (hA t ht h).trans (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    | succ n ih =>
      intro t ht h
      rw [pow_succ]
      linarith only [b t ht h,ih (t/16) (by positivity) (by linarith)]
  have c : Tendsto (fun n : ℕ => (2*C+(1/2)^n*A)*1) atTop (𝓝 (2*C)) := by
    simpa only [zero_mul,add_zero,mul_one] using
      (tendsto_const_nhds (x:=2*C)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
        (by norm_num)).mul_const A)
  exact ge_of_tendsto c (Eventually.of_forall fun n => e n 1 zero_lt_one le_rfl)

theorem ray_final (hf : Smooth f) (hy : y ∈ Qs R x) :
    (∫ z in Qs R x, (f z-f y)^4) ≤ 9437184 * R^4 * en₄ (Qs R x) (grad f) := by
  have p := en₄_nn (Qs R x) (grad f)
  have e := ray_boot (by positivity) (ray_rough hf hy) (fun t ht h => ray_split hf hy ht h)
  have r (z : V) : ray y 1 z = z := by simp [ray]
  simp only [dev,r] at e
  exact e.trans_eq (by ring)

#print axioms ray_final
end FHE.Interior
