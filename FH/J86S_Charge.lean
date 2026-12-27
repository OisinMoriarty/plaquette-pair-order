/-
Pathwise summation of fixed-label envelopes, followed by integration.
For a countable family the proof supplies almost-sure absolute
convergence, integrability and the exchange of sum and integral.
-/
import FH.J86S_Load
import FH.J86S_H19First

open MeasureTheory Filter Topology FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {L : ℕ} [NeZero L] {Q : HR.Path L}
  {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {g : Index Q → Q.Ω → ℝ}

/-- One contribution per oriented anchor, before multiplication by
deterministic coefficient bounds. -/
structure Weight (Q : HR.Path L) where
  val : Index Q → Q.Ω → ℝ
  nn : ∀ z ω, 0 ≤ val z ω
  int : ∀ z, Integrable (val z) Q.ℙ

namespace Weight
variable (V : Weight Q)

def cost : ℝ := ∑ z, ∫ ω, V.val z ω ∂Q.ℙ

theorem cost_nonneg : 0 ≤ V.cost :=
  Finset.sum_nonneg fun z _ => integral_nonneg (V.nn z)

def squares (h : Control Q f d g) : Weight Q where
  val z ω := g z ω ^ 2
  nn _ _ := sq_nonneg _
  int := h.int

theorem squares_cost (h : Control Q f d g) :
    (squares h).cost = budget Q g := rfl

variable [IsProbabilityMeasure Q.ℙ]

def ones (Q : HR.Path L) [IsProbabilityMeasure Q.ℙ] : Weight Q where
  val _ _ := 1
  nn _ _ := zero_le_one
  int _ := integrable_const 1

def mixed (h : Control Q f d g) : Weight Q where
  val z ω := 1 + g z ω ^ 2
  nn _ _ := add_nonneg zero_le_one (sq_nonneg _)
  int z := (integrable_const 1).add (h.int z)

theorem ones_cost (Q : HR.Path L) [IsProbabilityMeasure Q.ℙ] :
    (ones Q).cost = 2 * (Nn L * Q.J) := by
  simp only [cost,ones,integral_const,measureReal_univ_eq_one,one_smul,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,index_count]

theorem mixed_cost (h : Control Q f d g) :
    (mixed h).cost = 2 * (Nn L * Q.J) + budget Q g := by
  unfold cost mixed
  simp only [integral_add (integrable_const (1:ℝ)) (h.int _), integral_const,
    measureReal_univ_eq_one, one_smul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,index_count,budget]

end Weight

variable {α : Type*} {B : J86.Book L Q.J α}
  {Y : Type*} [NormedAddCommGroup Y]
  {n : ℕ} {C δ : ℝ} {V : Weight Q} {F : α → Q.Ω → Y}

/-- One fixed-support bound. All constants multiplying the mass belong
in C. The field, sampled times, and coefficients may be correlated. -/
structure Charge (B : J86.Book L Q.J α) (n : ℕ) (C : ℝ)
    (V : Weight Q) (F : α → Q.Ω → Y) : Prop where
  nn : 0 ≤ C
  meas : ∀ a, AEStronglyMeasurable (F a) Q.ℙ
  dom : ∀ a, ∀ᵐ ω ∂Q.ℙ, ‖F a ω‖ ≤ C * load B n a (fun z => V.val z ω)

namespace Charge
variable (h : Charge B n C V F)

include h

theorem integrable (a : α) : Integrable (F a) Q.ℙ := by
  have hi : Integrable (fun ω => ∑ z ∈ legs B a, V.val z ω) Q.ℙ :=
    integrable_finset_sum _ fun z _ => V.int z
  exact ((hi.const_mul (B.w a ^ n * B.mass a)).const_mul C).mono'
    (h.meas a) (h.dom a)

theorem one (a : α) : (∫ ω, ‖F a ω‖ ∂Q.ℙ) ≤ C * load B n a
    (fun z => ∫ ω, V.val z ω ∂Q.ℙ) := by
  have hi : Integrable (fun ω => ∑ z ∈ legs B a, V.val z ω) Q.ℙ :=
    integrable_finset_sum _ fun z _ => V.int z
  have hu := ((hi.const_mul (B.w a ^ n * B.mass a)).const_mul C)
  refine (integral_mono_ae (h.integrable a).norm hu (h.dom a)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finset_sum _ fun z _ => V.int z]
  exact le_rfl

theorem finite_cost (h8 : B.H8 n δ) (s : Finset α) :
    ∑ a ∈ s, (∫ ω, ‖F a ω‖ ∂Q.ℙ) ≤ C * δ * V.cost := by
  refine (Finset.sum_le_sum fun a _ => h.one a).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (load_sum h8 (fun z => integral_nonneg (V.nn z)) s) h.nn

theorem finite [NormedSpace ℝ Y] (h8 : B.H8 n δ) (s : Finset α) :
    Integrable (fun ω => ∑ a ∈ s, F a ω) Q.ℙ ∧
    ‖∫ ω, ∑ a ∈ s, F a ω ∂Q.ℙ‖ ≤ C * δ * V.cost := by
  refine ⟨integrable_finset_sum _ fun a _ => h.integrable a, ?_⟩
  rw [integral_finset_sum _ fun a _ => h.integrable a]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun a _ => norm_integral_le_integral_norm (F a)).trans
      (h.finite_cost h8 s))

theorem summable_integrals (h8 : B.H8 n δ) :
    Summable (fun a => ∫ ω, ‖F a ω‖ ∂Q.ℙ) :=
  summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (h.finite_cost h8)

theorem abs_cost (h8 : B.H8 n δ) :
    ∑' a, (∫ ω, ‖F a ω‖ ∂Q.ℙ) ≤ C * δ * V.cost :=
  (h.summable_integrals h8).tsum_le_of_sum_le (h.finite_cost h8)

variable [Countable α]

theorem ae_absolute (h8 : B.H8 n δ) :
    ∀ᵐ ω ∂Q.ℙ, Summable (fun a => ‖F a ω‖) ∧
      (∑' a, ‖F a ω‖) ≤ C * δ * (∑ z, V.val z ω) := by
  filter_upwards [ae_all_iff.mpr h.dom] with ω hw
  have hu : ∀ s : Finset α, ∑ a ∈ s, ‖F a ω‖ ≤ C * δ * (∑ z, V.val z ω) := by
    intro s
    refine (Finset.sum_le_sum fun a _ => hw a).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (load_sum h8 (fun z => V.nn z ω) s) h.nn
  have ha := summable_of_sum_le (fun _ => norm_nonneg _) hu
  exact ⟨ha, ha.tsum_le_of_sum_le hu⟩

variable [NormedSpace ℝ Y] [CompleteSpace Y]

theorem integrable_tsum (h8 : B.H8 n δ) :
    Integrable (fun ω => ∑' a, F a ω) Q.ℙ := by
  have hm : AEStronglyMeasurable (fun ω => ∑' a, F a ω) Q.ℙ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset α))
      (f := fun s ω => ∑ a ∈ s, F a ω)
      (fun s => (h.finite h8 s).1.aestronglyMeasurable) ?_
    filter_upwards [h.ae_absolute h8] with ω hw
    exact hw.1.of_norm.hasSum
  have hi : Integrable (fun ω => ∑ z, V.val z ω) Q.ℙ :=
    integrable_finset_sum _ fun z _ => V.int z
  apply (hi.const_mul (C * δ)).mono' hm
  filter_upwards [h.ae_absolute h8] with ω hw
  exact (norm_tsum_le_tsum_norm hw.1).trans hw.2

theorem all (h8 : B.H8 n δ) :
    Integrable (fun ω => ∑' a, F a ω) Q.ℙ ∧
    (∫ ω, ∑' a, F a ω ∂Q.ℙ) = ∑' a, ∫ ω, F a ω ∂Q.ℙ ∧
    ‖∫ ω, ∑' a, F a ω ∂Q.ℙ‖ ≤ C * δ * V.cost := by
  have hs := h.summable_integrals h8
  have he := integral_tsum_of_summable_integral_norm h.integrable hs
  refine ⟨h.integrable_tsum h8, he.symm, ?_⟩
  rw [← he]
  have hh : ∀ a, ‖∫ ω, F a ω ∂Q.ℙ‖ ≤ ∫ ω, ‖F a ω‖ ∂Q.ℙ :=
    fun a => norm_integral_le_integral_norm (F a)
  have ha := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  exact (norm_tsum_le_tsum_norm ha).trans ((ha.tsum_le_tsum hh hs).trans (h.abs_cost h8))

end Charge
end FH.J86S
#print axioms FH.J86S.Weight.cost_nonneg
#print axioms FH.J86S.Weight.squares_cost
#print axioms FH.J86S.Weight.ones_cost
#print axioms FH.J86S.Weight.mixed_cost
#print axioms FH.J86S.Charge.integrable
#print axioms FH.J86S.Charge.one
#print axioms FH.J86S.Charge.finite_cost
#print axioms FH.J86S.Charge.finite
#print axioms FH.J86S.Charge.summable_integrals
#print axioms FH.J86S.Charge.abs_cost
#print axioms FH.J86S.Charge.ae_absolute
#print axioms FH.J86S.Charge.integrable_tsum
#print axioms FH.J86S.Charge.all
