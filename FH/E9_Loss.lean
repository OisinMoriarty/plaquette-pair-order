/-
FH.E9_Loss. Error estimates for the smooth approximations.
-/
import FH.E9_Envelope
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

theorem Vanish.control (h : Vanish U φ) (C : ℝ)
    (hm : ∀ n, Measurable (ψ n)) (hn : ∀ n y, 0 ≤ ψ n y)
    (b : ∀ n y, ψ n y ≤ C*φ n y) : Vanish U ψ := by
  have i : ∀ᶠ n in atTop, IntegrableOn (ψ n) U := by
    filter_upwards [h.integrable] with n d
    exact (d.const_mul C).mono' (hm n).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)];exact b _ _)
  refine ⟨hn,i,?_⟩
  have d := h.tend.const_mul C
  rw [mul_zero] at d
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (hn n)) ?_ d
  filter_upwards [h.integrable,i] with n p q
  rw [← integral_const_mul]
  exact integral_mono q (p.const_mul C) (b n)

theorem Vanish.mono (h : Vanish U φ) (e : W ⊆ U) : Vanish W φ := by
  refine ⟨h.nonneg,h.integrable.mono fun _ i => i.mono_set e,?_⟩
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg (h.nonneg n)) ?_ h.tend
  filter_upwards [h.integrable] with n i
  exact setIntegral_mono_set i (Eventually.of_forall (h.nonneg n)) e.eventuallyLE

theorem Two.loss (h : Two U φ f) : Vanish U (fun n y => (φ n y-f y)^2) :=
  ⟨fun _ _ => sq_nonneg _,Eventually.of_forall fun n => ((h.seq n).sub h.lim).isq,h.tv⟩

theorem VTwo.loss (h : VTwo U S P) : Vanish U (fun n y => sq (S n y-P y)) :=
  ⟨fun _ _ => sq_nn _,Eventually.of_forall fun n => ((h.seq n).sub h.lim).isq,h.dist⟩

theorem Four.sub (h : Four U f) (a : Four U u) : Four U (fun y => f y-u y) := by
  have m := h.meas.sub a.meas
  refine ⟨m,((h.int.add a.int).const_mul 8).mono' (m.pow_const 4).aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg (fourth_nn _)]
    simpa [sub_eq_add_neg,show (-u y)^4 = u y^4 by ring] using four_add (f y) (-u y)

theorem FourLim.loss (h : FourLim U φ f) : Vanish U (fun n y => (φ n y-f y)^4) :=
  ⟨fun _ _ => fourth_nn _,Eventually.of_forall fun n => ((h.seq n).sub h.lim).int,h.tv⟩

theorem sq_four (p : V) : sq p ^ 2 ≤ 3*(∑ i, (p i)^4) := by
  have e := dot_sq (fun _ => 1) (fun i => p i^2)
  simpa [sq,dot,←pow_mul] using e

theorem quad_four (p q : V) : sq (p+q) ^ 2 ≤ 8*(sq p^2+sq q^2) := by
  nlinarith only [pow_le_pow_left₀ (sq_nn _) (quad_bound p q) 2,sq_nonneg (sq p-sq q)]

#print axioms FourLim.loss
end FHE.Interior
