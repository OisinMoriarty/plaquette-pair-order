/-
Sums of connected coefficients at a fixed volume. The contribution
of one support is measured before its expectation, with both fixed
link-cell labels and the multiplicity of density labels retained.
-/
import FH.J86S_Fixed
import FH.J86S_Charge
import FH.J86S_Rate

open MeasureTheory Filter FH.HI FH.HR
noncomputable section
namespace FH.J86S

/-- Finite label subfamilies or the full countable family. -/
inductive Scope (α : Type*)
  | finite (s : Finset α)
  | series (h : Countable α)

variable {α Ω : Type*} [MeasurableSpace Ω]

def Scope.sum (S : Scope α) (F : α → Ω → ℂ) (ω : Ω) : ℂ :=
  match S with
  | .finite s => ∑ a ∈ s, F a ω
  | .series _ => ∑' a, F a ω

/-- The real part of the expectation. mean_re passes it inside the integral. -/
def Scope.mean (S : Scope α) (P : Measure Ω) (F : α → Ω → ℂ) : ℝ :=
  (∫ ω, S.sum F ω ∂P).re

variable {L : ℕ} [NeZero L] {Q : HR.Path L} {B : J86.Book L Q.J α}
  {g : Index Q → Q.Ω → ℝ} {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {A F δ : ℝ} {n : ℕ} {V : Weight Q} {G : α → Q.Ω → ℂ}

theorem Charge.sum_mean (h : Charge B n A V G) (h8 : B.H8 n δ) (S : Scope α) :
    Integrable (S.sum G) Q.ℙ ∧ |S.mean Q.ℙ G| ≤ A * δ * V.cost := by
  unfold Scope.mean
  cases S with
  | finite s =>
    obtain ⟨hi,hb⟩ := h.finite h8 s
    exact ⟨hi,(Complex.abs_re_le_norm _).trans hb⟩
  | series hc =>
    haveI : Countable α := hc
    obtain ⟨hi,-,hb⟩ := h.all h8
    exact ⟨hi,(Complex.abs_re_le_norm _).trans hb⟩

theorem Charge.mean_re (h : Charge B n A V G) (h8 : B.H8 n δ) (S : Scope α) :
    S.mean Q.ℙ G = ∫ ω, (S.sum G ω).re ∂Q.ℙ := by
  exact (integral_re (h.sum_mean h8 S).1).symm

/-- Apply the finite intersection of a.e. statements over admissible
labels. No quantification over times is moved past the null set here. -/
theorem ae_finset {P : Measure Ω} {s : Finset α} {p : Ω → α → Prop}
    (h : ∀ a ∈ s, ∀ᵐ ω ∂P, p ω a) : ∀ᵐ ω ∂P, ∀ a ∈ s, p ω a :=
  (ae_ball_iff s.countable_toSet).mpr h

/-- The two currents of the connected correction have already been
paired with the corresponding singleton density samples. -/
theorem aa_charge (hg : Control Q f d g) (hl : LeftVersion Q) (hA : 0 ≤ A)
    {K : α → Q.Ω → Index Q → Index Q → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a,
      Fixed Q f d ![i,j] (A * B.mass a) (fun ω => K a ω i j)) :
    Charge B 3 (16 * A) (Weight.squares hg) (fun a ω => aa B a (K a ω)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a
    unfold aa
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun j hj => (hk a i hi j hj).meas
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a, ∀ j ∈ legs B a,
        ‖K a ω i j‖ ≤ A * B.mass a * (g i ω * g j ω) :=
      ae_finset fun i hi => ae_finset fun j hj => (hk a i hi j hj).eval2 hg hl
    filter_upwards [he] with ω hw
    exact aa_bound B a (g := fun i => g i ω) hA hw

variable [IsProbabilityMeasure Q.ℙ]

/-- Item 7. -/
theorem aav_charge (hg : Control Q f d g) (hl : LeftVersion Q)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {K : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a,
      Fixed Q f d ![j] (A * B.mass a) (fun ω => K a ω i j x)) :
    Charge B 6 (128 * A * F) (Weight.mixed hg) (fun a ω => aav B a f (K a ω)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a
    unfold aav
    exact Finset.aestronglyMeasurable_fun_sum _ fun j hj =>
      Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun x hx =>
        (hk a i hi j hj x hx).meas.const_mul _
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a,
        ‖K a ω i j x‖ ≤ A * B.mass a * g j ω :=
      ae_finset fun i hi => ae_finset fun j hj => ae_finset fun x hx =>
        (hk a i hi j hj x hx).eval1 hg hl
    filter_upwards [he] with ω hw
    exact aav_bound B a hA hF hf (fun j => hg.nn j ω) hw

/-- Item 8. The transpose affects which R is sampled. -/
theorem aavMirror_charge (hg : Control Q f d g) (hl : LeftVersion Q)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {K : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ y ∈ B.X a,
      Fixed Q f d ![i] (A * B.mass a) (fun ω => K a ω i j y)) :
    Charge B 6 (128 * A * F) (Weight.mixed hg) (fun a ω => aavMirror B a f (K a ω)) :=
  aav_charge hg hl hA hF hf (K := fun a ω j i y => K a ω i j y)
    (fun a j hj i hi y hy => hk a i hi j hj y hy)

/-- Item 11. No singleton samples or assumptions on their versions. -/
theorem aavv_charge (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {K : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → J86.Cell L Q.J → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
      AEStronglyMeasurable (fun ω => K a ω i j x y) Q.ℙ ∧
      ∀ᵐ ω ∂Q.ℙ, ‖K a ω i j x y‖ ≤ A * B.mass a) :
    Charge B 9 (1024 * A * F^2) (Weight.ones Q) (fun a ω => aavv B a f (K a ω)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a
    unfold aavv
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun j hj =>
      Finset.aestronglyMeasurable_fun_sum _ fun x hx =>
      Finset.aestronglyMeasurable_fun_sum _ fun y hy =>
        ((hk a i hi j hj x hx y hy).1.const_mul _).const_mul _
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
        ‖K a ω i j x y‖ ≤ A * B.mass a :=
      ae_finset fun i hi => ae_finset fun j hj => ae_finset fun x hx => ae_finset fun y hy =>
        (hk a i hi j hj x hx y hy).2
    filter_upwards [he] with ω hw
    exact aavv_bound B a hA hF hf hw

end FH.J86S
#print axioms FH.J86S.Charge.sum_mean
#print axioms FH.J86S.Charge.mean_re
#print axioms FH.J86S.ae_finset
#print axioms FH.J86S.aa_charge
#print axioms FH.J86S.aav_charge
#print axioms FH.J86S.aavMirror_charge
#print axioms FH.J86S.aavv_charge
