/-
FH.E9_Weight. Bounded multipliers and strong local convergence component by component.
-/
import FH.E9_Moll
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

structure Bounded (f : V → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ M, ∀ x, |f x| ≤ M

theorem _root_.FHE.Test.bounded (h : Test U f) : Bounded f :=
  ⟨h.1.continuous.measurable,by
    simpa [Real.norm_eq_abs] using h.2.1.exists_bound_of_continuous h.1.continuous⟩

theorem _root_.FHE.Test.dbounded (h : Test U f) (i : Fin 3) :
    Bounded (fun x => grad f x i) :=
  ⟨(grad_cont h.1 i).measurable,by simpa [Real.norm_eq_abs] using
    (test_grad_cs h i).exists_bound_of_continuous (grad_cont h.1 i)⟩

theorem sq_prod_le {a b M : ℝ} (h : |a| ≤ M) : (a*b)^2 ≤ M^2*b^2 := by
  rw [mul_pow]
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at this
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

theorem _root_.FHE.L2s.coeff (h : L2s U f) (g₀ : Bounded g) : L2s U (fun x => g x * f x) := by
  obtain ⟨M,k⟩ := g₀.bound
  apply L2s.of_sq (g₀.meas.mul h.1)
  refine Integrable.mono' (h.isq.const_mul (M^2))
    (((g₀.meas.mul h.1).pow_const _).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_prod_le (k x)

theorem Two.coeff (h : Two U φ f) (g₀ : Bounded g) :
    Two U (fun n x => g x * φ n x) (fun x => g x * f x) := by
  refine ⟨fun n => (h.seq n).coeff g₀,h.lim.coeff g₀,?_⟩
  obtain ⟨M,k⟩ := g₀.bound
  have z := h.tv.const_mul (M^2)
  rw [mul_zero] at z
  refine squeeze_zero (fun _ => nn₂ _ _) (fun n => ?_) z
  simp only [← mul_sub,mass₂,←integral_const_mul]
  have d := (h.seq n).sub h.lim
  exact integral_mono (d.coeff g₀).isq (d.isq.const_mul _) fun x => sq_prod_le (k x)

theorem by_comp (h : ∀ i, L2s U (fun x => P x i)) : L2v U P := by
  apply L2v.of_int (measurable_pi_lambda _ fun i => (h i).1)
  unfold sq
  simp only [Fin.sum_univ_three]
  exact ((h 0).isq.add (h 1).isq).add (h 2).isq

theorem _root_.FHE.L2v.coeff (h : L2v U P) (g₀ : Bounded g) :
    L2v U (fun x => g x • P x) := by_comp fun i => (h.comp i).coeff g₀

theorem ip_split (p : L2v U P) (j : L2v U J) :
    ip U J P = ∑ i, ∫ x in U, J x i * P x i :=
  integral_finset_sum _ fun i _ => (j.comp i).pair (p.comp i)

theorem en_split (p : L2v U P) :
    en U P = ∑ i, mass₂ U (fun x => P x i) :=
  integral_finset_sum _ fun i _ => (p.comp i).isq

def VTwo (U : Set V) (S : ℕ → V → V) (P : V → V) :=
  ∀ i, Two U (fun n x => S n x i) (fun x => P x i)

namespace VTwo

theorem seq (h : VTwo U S P) (n : ℕ) : L2v U (S n) := by_comp fun i => (h i).seq n
theorem lim (h : VTwo U S P) : L2v U P := by_comp fun i => (h i).lim
theorem const (p : L2v U P) : VTwo U (fun _ => P) P := fun i => Two.const (p.comp i)
theorem inner (h : VTwo U S P) (k : VTwo U T J) :
    Tendsto (fun n => ip U (S n) (T n)) atTop (𝓝 (ip U P J)) := by
  simp only [ip_split (k.seq _) (h.seq _),ip_split k.lim h.lim]
  exact tendsto_finset_sum _ fun i _ => (h i).pair (k i)
theorem energy (h : VTwo U S P) :
    Tendsto (fun n => en U (S n)) atTop (𝓝 (en U P)) := by
  simp only [en_split (h.seq _),en_split h.lim]
  exact tendsto_finset_sum _ fun i _ => (h i).mass

theorem plus (h : VTwo U S P) (k : VTwo U T J) :
    VTwo U (fun n x => S n x + T n x) (fun x => P x + J x) :=
  fun i => (h i).add (k i)
theorem coeff (h : VTwo U S P) (g₀ : Bounded g) :
    VTwo U (fun n x => g x • S n x) (fun x => g x • P x) :=
  fun i => (h i).coeff g₀

end VTwo
#print axioms VTwo.inner
end FHE.Interior
