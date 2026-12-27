/-
FH.E9_Step. A bounded increasing test for weak functions.
-/
import FH.E9_Reverse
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

theorem bdd_two (i : MeasurableSet U) (j : volume U < ⊤)
    (a : ∀ n, Measurable (φ n)) (b : Measurable f)
    (v : ∀ n y, |φ n y| ≤ M) (w : ∀ y, |f y| ≤ M)
    (e : ∀ᵐ y ∂volume.restrict U, Tendsto (fun n => φ n y) atTop (𝓝 (f y))) :
    Two U φ f := by
  refine ⟨fun n => L2s.bdd j (a n) (fun _ _ => v n _) i,
    L2s.bdd j b (fun _ _ => w _) i,?_⟩
  have c : IntegrableOn (fun _ => (M+M)^2) U := integrableOn_const j.ne
  have s : Tendsto (fun n => ∫ y in U, (φ n y-f y)^2) atTop
      (𝓝 (∫ _ in U, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (((a n).sub b).pow_const _).aestronglyMeasurable) c
      (fun n => Eventually.of_forall fun y => ?_) ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (v n y) (w y))) _
    · filter_upwards [e] with y hy
      simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using (hy.sub_const (f y)).pow 2
  rwa [integral_zero] at s

theorem step_abs (a : ℝ) : |step a| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem step_nonneg (a : ℝ) : 0 ≤ deriv step a := Real.smoothTransition.monotone.deriv_nonneg

theorem weak_step (hs : s < R) (h : W12 (Qs R x) u P) :
    W12 (Qs s x) (fun y => step (u y)) (fun y => deriv step (u y) • P y) := by
  obtain ⟨φ,m,a,b⟩ := approximation hs h
  obtain ⟨r,h₁,k⟩ := a.extract
  obtain ⟨M,_,z,_⟩ := step_limits
  have c := step_sm.continuous
  have d := step_sm.continuous_deriv (by simp)
  have i := meas_Qs s x
  have j := box_fin s x
  have l := bdd_two i j (φ:=fun n y => step (φ (r n) y)) (f:=fun y => step (u y))
    (fun n => c.measurable.comp (a.seq _).1) (c.measurable.comp h.fn.1)
    (fun _ _ => step_abs _) (fun _ => step_abs _)
    (k.mono fun _ hy => (c.tendsto _).comp hy)
  have l' := bdd_two i j (φ:=fun n y => deriv step (φ (r n) y)) (f:=fun y => deriv step (u y))
    (fun n => d.measurable.comp (a.seq _).1) (d.measurable.comp h.fn.1)
    (fun _ _ => z _) (fun _ => z _)
    (k.mono fun _ hy => (d.tendsto _).comp hy)
  refine ⟨l.lim,b.lim.coeff ⟨l'.lim.1,⟨M,fun _ => z _⟩⟩,fun η g i => ?_⟩
  have t : Two (Qs s x) (fun n y => grad (φ (r n)) y i) (fun y => P y i) :=
    ⟨fun _ => (b i).seq _,(b i).lim,(b i).tv.comp h₁.tendsto_atTop⟩
  have p := l.inner (g.gr₂.comp i)
  have q := (t.pair (l'.coeff g.bounded)).neg
  have e n := ibp (f:=fun y => step (φ (r n) y)) (step_sm.comp (m _)) g i
  simp only [grad_chain (step_sm.differentiable (by simp)) (m _)] at e
  simp only [Pi.smul_apply,smul_eq_mul]
  simp only [show ∀ a b c : ℝ, a*(b*c) = c*a*b by intros;ring] at q
  exact tendsto_nhds_unique p (q.congr fun n => (e n).symm)

#print axioms weak_step
end FHE.Interior
