/-
FH.E9_Affine. Smooth transitions of affine coordinates and their gradients.
-/
import FH.E9_Caccioppoli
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

abbrev step := Real.smoothTransition

theorem grad_sm (hf : Smooth f) (i : Fin 3) : Smooth (fun x => grad f x i) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem _root_.FHE.Test.der (h : Test U f) (i : Fin 3) :
    Test U (fun x => grad f x i) := by
  refine ⟨grad_sm h.1 i,test_grad_cs h i,?_⟩
  refine Set.Subset.trans ?_ h.2.2
  exact closure_minimal (fun x hx => by
    by_contra k
    exact hx (by dsimp only;rw [grad_off k]; rfl)) (isClosed_tsupport f)

theorem grad_chain {χ : ℝ → ℝ} (hc : Differentiable ℝ χ)
    (hf : Smooth f) (x : V) (i : Fin 3) :
    grad (fun y => χ (f y)) x i = deriv χ (f x) * grad f x i := by
  have b := (hc (f x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiable (by simp)) x).hasFDerivAt
  change (fderiv ℝ (χ ∘ f) x) (Pi.single i 1) = _
  rw [b.fderiv]
  rfl

theorem step_sm : ContDiff ℝ (⊤ : ℕ∞) step := Real.smoothTransition.contDiff

theorem step_support : HasCompactSupport (deriv step) := by
  apply HasCompactSupport.intro (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  intro x hx
  by_cases h : x < 0
  · have k : step =ᶠ[𝓝 x] (fun _ => 0) :=
      (gt_mem_nhds h : ∀ᶠ y in 𝓝 x, y < 0).mono fun _ hy =>
        Real.smoothTransition.zero_of_nonpos hy.le
    rw [k.deriv_eq,deriv_const]
  · have b : 1 < x := lt_of_not_ge fun e => hx ⟨not_lt.mp h,e⟩
    have k : step =ᶠ[𝓝 x] (fun _ => 1) :=
      (lt_mem_nhds b : ∀ᶠ y in 𝓝 x, 1 < y).mono fun _ hy =>
        Real.smoothTransition.one_of_one_le hy.le
    rw [k.deriv_eq,deriv_const]

theorem step_limits : ∃ B : ℝ, 1 ≤ B ∧ (∀ y, |deriv step y| ≤ B) ∧
    (∀ y, |deriv (deriv step) y| ≤ B) := by
  have d := (contDiff_infty_iff_deriv.mp step_sm).2
  obtain ⟨A,a⟩ := step_support.exists_bound_of_continuous d.continuous
  obtain ⟨B,b⟩ := step_support.deriv.exists_bound_of_continuous
    (d.continuous_deriv (by simp))
  simp only [Real.norm_eq_abs] at a b
  exact ⟨max 1 (max A B), le_max_left _ _, fun y =>
    (a y).trans ((le_max_left _ _).trans (le_max_right _ _)),fun y =>
    (b y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

def linear (i : Fin 3) (a b : ℝ) (x : V) := b + a * x i

theorem linear_sm (i : Fin 3) (a b : ℝ) : Smooth (linear i a b) :=
  contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))

theorem lin_grad (x : V) (i j : Fin 3) (a b : ℝ) :
    grad (linear i a b) x j = a * (Pi.single j (1:ℝ) : V) i := by
  let π := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i)
  have h := ((π.hasFDerivAt (x:=x)).const_mul a).const_add b
  change fderiv ℝ (fun y => b + a * π y) x (Pi.single j 1) = _
  rw [h.fderiv]
  rfl

#print axioms step_limits
end FHE.Interior
