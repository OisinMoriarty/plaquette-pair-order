/-
Quantitative comparison by coupling two unnormalized finite measures to one dominating measure.
-/
import FH.CY_Couple
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

variable {H : Type} [MeasurableSpace H] {a b μ : Measure H}
    {g A δ : ℝ} {R : H → Prop}

def Coupled (a b μ : Measure H) (g : ℝ) (R : H → Prop) : Prop :=
  ∃ f k : H → ℝ≥0∞, Measurable f ∧ Measurable k ∧ a = μ.withDensity f ∧ b = μ.withDensity k ∧
    ∀ᵐ x ∂μ, (f x = 1 ∧ k x = 1 ∧ R x) ∨ (f x ≤ ENNReal.ofReal g ∧ k x = 0)

theorem Coupled.mono {T : H → Prop} (h : Coupled a b μ g R) (e : ∀ x, R x → T x) :
    Coupled a b μ g T := by
  obtain ⟨f,k,m,n,u,v,p⟩ := h
  refine ⟨f,k,m,n,u,v,p.mono fun x q => ?_⟩
  exact q.imp (fun t => ⟨t.1,t.2.1,e _ t.2.2⟩) id

theorem Coupled.bound (h : Coupled a b μ g R)
    {F G : H → ℂ} {E : H → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (a0 : 0 ≤ A) (d0 : 0 ≤ δ) (hf : Measurable F) (hk : Measurable G)
    (he : Integrable E μ)
    (p : ∀ᵐ x ∂μ, 0 ≤ E x ∧ ‖F x‖ ≤ A * E x ∧ (R x → ‖F x - G x‖ ≤ δ * E x)) :
    ‖(∫ x, F x ∂a) - ∫ x, G x ∂b‖ ≤ (g*A+δ) * ∫ x, E x ∂μ := by
  obtain ⟨f,k,m,n,rfl,rfl,t⟩ := h
  have ftop : ∀ᵐ x ∂μ, f x < ⊤ := t.mono fun _ v =>
    v.elim (fun q => q.1.trans_lt ENNReal.one_lt_top) (fun q => q.1.trans_lt ENNReal.ofReal_lt_top)
  have ktop : ∀ᵐ x ∂μ, k x < ⊤ := t.mono fun _ v =>
    v.elim (fun q => q.2.1.trans_lt ENNReal.one_lt_top) (fun q => q.2.trans_lt ENNReal.zero_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul m ftop,
      integral_withDensity_eq_integral_toReal_smul n ktop]
  have v : ∀ᵐ x ∂μ, ‖(f x).toReal • F x‖ ≤ A * E x ∧
      ‖(f x).toReal • F x - (k x).toReal • G x‖ ≤ (g*A + δ)*E x := by
    filter_upwards [t,p] with x s u
    obtain ⟨u0,u1,u2⟩ := u
    rcases s with ⟨s₁,s₂,s₃⟩|⟨s₁,s₂⟩
    · rw [s₁,s₂,ENNReal.toReal_one,one_smul,one_smul]
      exact ⟨u1,(u2 s₃).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) u0)⟩
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top s₁
    rw [ENNReal.toReal_ofReal g0] at e
    rw [s₂,ENNReal.toReal_zero,zero_smul,sub_zero,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have r := mul_le_mul e u1 (norm_nonneg _) g0
    rw [←mul_assoc] at r
    exact ⟨r.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left a0 g1) u0),
      r.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right d0) u0)⟩
  have i := (he.const_mul A).mono' (m.ennreal_toReal.smul hf).aestronglyMeasurable (v.mono fun _ => And.left)
  have j := (he.const_mul (g*A+δ)).mono'
    ((m.ennreal_toReal.smul hf).sub (n.ennreal_toReal.smul hk)).aestronglyMeasurable (v.mono fun _ => And.right)
  have l : Integrable (fun x => (k x).toReal • G x) μ :=
    (i.sub j).congr (Eventually.of_forall fun _ => sub_sub_cancel _ _)
  rw [←integral_sub i l,←integral_const_mul]
  exact norm_integral_le_of_norm_le (he.const_mul _) (v.mono fun _ => And.right)

#print axioms Coupled.bound
end FH.CY
