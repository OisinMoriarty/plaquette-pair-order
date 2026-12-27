/-
Build H19 correction charges before summing over supports.
-/
import FH.J86S_Connected
open MeasureTheory Filter FH.HI FH.HR
noncomputable section
namespace FH.J86S
variable {α : Type*} {L : ℕ} [NeZero L] {Q : HR.Path L} {B : J86.Book L Q.J α}
  {g : Index Q → Q.Ω → ℝ} {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
  {A F : ℝ}

/-- H19(i). Both density samples use the same link-cell. -/
theorem rate_charge (hg : Control Q f d g) (hl : LeftVersion Q) (hA : 0 ≤ A)
    {K : α → Q.Ω → Index Q → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a,
      Fixed Q f d ![i,i] (A * B.mass a) (fun ω => K a ω i)) :
    Charge B 0 A (Weight.squares hg) (fun a ω => rate B a (K a ω)) := by
  refine ⟨hA, ?_, ?_⟩
  · intro a
    unfold rate
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi => (hk a i hi).meas
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a,
        ‖K a ω i‖ ≤ A * B.mass a * (g i ω * g i ω) :=
      ae_finset fun i hi => (hk a i hi).eval2 hg hl
    filter_upwards [he] with ω hw
    exact rate_bound B a (g := fun i => g i ω) (fun i hi => by simpa [pow_two] using hw i hi)

variable [IsProbabilityMeasure Q.ℙ]

/-- H19(ii), including both placements. -/
theorem lv_charge (hg : Control Q f d g) (hl : LeftVersion Q)
    (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {K : α → Q.Ω → Index Q → J86.Cell L Q.J → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ x ∈ B.X a,
      Fixed Q f d ![i] (A * B.mass a) (fun ω => K a ω i x)) :
    Charge B 3 (16 * A * F) (Weight.mixed hg) (fun a ω => lv B a f (K a ω)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a
    unfold lv
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun x hx =>
        ((hk a i hi x hx).meas.const_mul _).const_mul _
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a, ∀ x ∈ B.X a,
        ‖K a ω i x‖ ≤ A * B.mass a * g i ω :=
      ae_finset fun i hi => ae_finset fun x hx => (hk a i hi x hx).eval1 hg hl
    filter_upwards [he] with ω hw
    exact lv_bound B a hA hF hf (fun i => hg.nn i ω) hw

/-- H19(iv). -/
theorem lvv_charge (hA : 0 ≤ A) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {K : α → Q.Ω → Index Q → J86.Cell L Q.J → J86.Cell L Q.J → ℂ}
    (hk : ∀ a, ∀ i ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
      AEStronglyMeasurable (fun ω => K a ω i x y) Q.ℙ ∧
      ∀ᵐ ω ∂Q.ℙ, ‖K a ω i x y‖ ≤ A * B.mass a) :
    Charge B 6 (64 * A * F^2) (Weight.ones Q) (fun a ω => lvv B a f (K a ω)) := by
  refine ⟨by positivity, ?_, ?_⟩
  · intro a
    unfold lvv
    exact Finset.aestronglyMeasurable_fun_sum _ fun i hi =>
      Finset.aestronglyMeasurable_fun_sum _ fun x hx =>
      Finset.aestronglyMeasurable_fun_sum _ fun y hy =>
        ((hk a i hi x hx y hy).1.const_mul _).const_mul _
  · intro a
    have he : ∀ᵐ ω ∂Q.ℙ, ∀ i ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
        ‖K a ω i x y‖ ≤ A * B.mass a :=
      ae_finset fun i hi => ae_finset fun x hx => ae_finset fun y hy =>
        (hk a i hi x hx y hy).2
    filter_upwards [he] with ω hw
    exact lvv_bound B a hA hF hf hw

end FH.J86S
#print axioms FH.J86S.rate_charge
#print axioms FH.J86S.lv_charge
#print axioms FH.J86S.lvv_charge
