/-
H.13 items 2–4, 9–10 with actual links and finite book subfamilies.
The fixed-label inputs describe factorizations of the already
differentiated kernels after centering, not estimates on the five items.
-/
import FH.J86M_Representation
import FH.J86M_Geometry

open MeasureTheory FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86M

theorem L1Budget.scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℂ} {b F : ℝ} (h : L1Budget P Z b) {a : ℂ} (ha : ‖a‖ ≤ F) :
    L1Budget P (fun ω => a * Z ω) (F * b) := by
  refine ⟨h.int.const_mul _, ?_⟩
  simp only [norm_mul, integral_const_mul]
  exact mul_le_mul ha h.le (integral_nonneg fun _ => norm_nonneg _)
    ((norm_nonneg _).trans ha)

variable {L : ℕ} [NeZero L] {α : Type*}
  (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
  (B : J86.Book L Q.J α)

/-- Current weighted by the true oriented column difference. -/
def column (c : HI.Site L) (x : J86.Cell L Q.J) (s t : ℝ) (ω : Q.Ω) : ℝ :=
  current Q (fun i => f i x.1 - f i c) x.2 ω s t

def field (z : Link L × Fin Q.J) (s _t : ℝ) (ω : Q.Ω) : ℝ :=
  Rt Q f d z.1 z.2 s ω

/-- Item 2. A representation at fixed density labels, after centering
both columns in the full kernel. -/
def VVEntry (K : ℝ) (a : α) (Z : VV L Q.J → Q.Ω → ℂ) : Prop :=
  ∀ i ∈ vvLabels (B.X a), Piece Q.ℙ (column Q f (B.center a).1 i.1)
    (column Q f (B.center a).1 i.2) (Z i) (K * B.mass a)

/-- Item 3 or 4. The first label is the bond with the singleton field,
and the second is the density on the other current. -/
def AVEntry (K : ℝ) (a : α) (Z : AV L Q.J → Q.Ω → ℂ) : Prop :=
  ∀ i ∈ avLabels (B.X a), Piece Q.ℙ (field Q f d (idx i.1))
    (column Q f (B.center a).1 i.2) (Z i) (K * B.mass a)

/-- Item 9 or 10. Z omits the deterministic attached factor f.
The first density is sampled at that current, the other at the singleton. -/
def AVVEntry (K : ℝ) (a : α) (Z : AVV L Q.J → Q.Ω → ℂ) : Prop :=
  ∀ i ∈ avvLabels (B.X a), Piece Q.ℙ (fun _ _ _ => 1)
    (column Q f (B.center a).1 i.2.2) (Z i) (K * B.mass a)

def vvValue (a : α) (Z : VV L Q.J → Q.Ω → ℂ) (ω : Q.Ω) : ℂ :=
  ∑ i ∈ vvLabels (B.X a), Z i ω

def avValue (a : α) (Z : AV L Q.J → Q.Ω → ℂ) (ω : Q.Ω) : ℂ :=
  ∑ i ∈ avLabels (B.X a), Z i ω

def avvValue (a : α) (Z : AVV L Q.J → Q.Ω → ℂ) (ω : Q.Ω) : ℂ :=
  ∑ i ∈ avvLabels (B.X a), (f (idx i.1).1 i.2.1.1 : ℂ) * Z i ω

omit [NeZero L] in
theorem sup_one (hp : IsProbabilityMeasure Q.ℙ) :
    Q.SupL2 (fun _ _ _ => 1) 1 := by
  letI := hp
  exact ⟨fun _ => 1, by simp, by simp, zero_le_one, by simp⟩

variable {Q f d B} {K C F δ : ℝ} {S : Link L × Fin Q.J → ℝ}

/-- The fixed label is selected before applying the outer L² bound.
H18 gives one event for every interval, including random ones. -/
theorem column_sup (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (a : α) {x : J86.Cell L Q.J} (hx : x ∈ B.X a) :
    Q.SupL2 (column Q f (B.center a).1 x) (C * B.w a) :=
  Q84M.sup_mono ((ha x.2).1 x.1 (B.center a).1)
    (mul_le_mul_of_nonneg_left (B.dist_le a x hx _ (B.mem a)) hC)

theorem vv_entry (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    {a : α} {Z : VV L Q.J → Q.Ω → ℂ} (hz : VVEntry Q f B K a Z) :
    L1Budget Q.ℙ (vvValue Q B a Z) (∑ _ ∈ vvLabels (B.X a), vvCost B K C a) := by
  refine L1Budget.sum _ _ _ fun i hi => ?_
  have hp := Finset.mem_product.mp hi
  exact (hz i hi).budget (mul_nonneg hK (B.nonneg a))
    (column_sup hC ha a hp.1) (column_sup hC ha a hp.2)

theorem av_entry (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hr : ∀ z, Q.SupL2 (field Q f d z) (S z))
    {a : α} {Z : AV L Q.J → Q.Ω → ℂ} (hz : AVEntry Q f d B K a Z) :
    L1Budget Q.ℙ (avValue Q B a Z) (∑ i ∈ avLabels (B.X a), avCost B K C S a i) := by
  refine L1Budget.sum _ _ _ fun i hi => ?_
  have hm := mul_nonneg hK (B.nonneg a)
  refine ((hz i hi).budget hm (hr _) (column_sup hC ha a (Finset.mem_product.mp hi).2)).mono ?_
  unfold avCost
  refine mul_le_mul_of_nonneg_left ?_ hm
  nlinarith [sq_nonneg (S (idx i.1) - C * B.w a), sq_nonneg (S (idx i.1)), sq_nonneg (C * B.w a)]

theorem avv_entry (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hp : IsProbabilityMeasure Q.ℙ) (hf : ∀ i x, |f i x| ≤ F)
    {a : α} {Z : AVV L Q.J → Q.Ω → ℂ} (hz : AVVEntry Q f B K a Z) :
    L1Budget Q.ℙ (avvValue Q f B a Z) (∑ _ ∈ avvLabels (B.X a), avvCost B K F C a) := by
  refine L1Budget.sum _ _ _ fun i hi => ?_
  have hh := (Finset.mem_product.mp (Finset.mem_product.mp hi).2).2
  have hu := (hz i hi).budget (mul_nonneg hK (B.nonneg a))
    (sup_one Q hp) (column_sup hC ha a hh)
  have hh' : ‖(f (idx i.1).1 i.2.1.1 : ℂ)‖ ≤ F := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hf _ _
  exact (hu.scale hh').mono (le_of_eq (by unfold avvCost; ring))

/-- Item 2 on any finite set of labels. -/
theorem vv_finite (h8 : B.H8 8 δ) (s : Finset α)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    {Z : α → VV L Q.J → Q.Ω → ℂ} (hz : ∀ a ∈ s, VVEntry Q f B K a (Z a)) :
    L1Budget Q.ℙ (fun ω => ∑ a ∈ s, vvValue Q B a (Z a) ω)
      (64 * K * C^2 * δ * (Nn L * Q.J)) :=
  (L1Budget.sum s _ _ fun a he => vv_entry hK hC ha (hz a he)).mono (vv_cost h8 s hK C)

/-- Item 3 or 4 on any finite set of labels. The only squared-field
budget is the very same sum over links and time cells used in H19. -/
theorem av_finite (h8 : B.H8 8 δ) (s : Finset α)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hr : ∀ z, Q.SupL2 (field Q f d z) (S z))
    {Z : α → AV L Q.J → Q.Ω → ℂ} (hz : ∀ a ∈ s, AVEntry Q f d B K a (Z a)) :
    L1Budget Q.ℙ (fun ω => ∑ a ∈ s, avValue Q B a (Z a) ω)
      (128 * K * C^2 * δ * (Nn L * Q.J) + 8 * K * δ * ∑ z, S z ^ 2) :=
  (L1Budget.sum s _ _ fun a he => av_entry hK hC ha hr (hz a he)).mono (av_cost h8 s hK C S)

/-- Item 9 or 10, including the actual attached column. -/
theorem avv_finite (h8 : B.H8 10 δ) (s : Finset α)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ k : Fin Q.J, H18Cell Q f d k C)
    (hp : IsProbabilityMeasure Q.ℙ) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    {Z : α → AVV L Q.J → Q.Ω → ℂ} (hz : ∀ a ∈ s, AVVEntry Q f B K a (Z a)) :
    L1Budget Q.ℙ (fun ω => ∑ a ∈ s, avvValue Q f B a (Z a) ω)
      (1024 * K * F * C * δ * (Nn L * Q.J)) :=
  (L1Budget.sum s _ _ fun a he => avv_entry hK hC ha hp hf (hz a he)).mono
    (avv_cost h8 s hK hF hC)

end FH.J86M
#print axioms FH.J86M.L1Budget.scale
#print axioms FH.J86M.sup_one
#print axioms FH.J86M.column_sup
#print axioms FH.J86M.vv_entry
#print axioms FH.J86M.av_entry
#print axioms FH.J86M.avv_entry
#print axioms FH.J86M.vv_finite
#print axioms FH.J86M.av_finite
#print axioms FH.J86M.avv_finite
