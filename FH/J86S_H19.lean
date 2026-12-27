/-
Both H19 estimates at a fixed point. The differentiated expansion
and the exact matrix bound enter on the upper side only.
-/
import FH.J86S_Absorb

open MeasureTheory FH.HI FH.HR FH.Q84M
noncomputable section
namespace FH.J86S

variable {α ι : Type*} {L : ℕ} [NeZero L] {Q : HR.Path L}
    {B : J86.Book L Q.J α}
    {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
    {g : Index Q → Q.Ω → ℝ} {m F T H K δ β M U C η exact3 iii : ℝ}

/-- The three corrections containing an l leg at the same support
as all other kernel legs. H19(iii) is separate. -/
structure Rates (Q : HR.Path L) (α : Type*) where
  l : α → Q.Ω → Index Q → ℂ
  l_v : α → Q.Ω → Index Q → J86.Cell L Q.J → ℂ
  l_vv : α → Q.Ω → Index Q → J86.Cell L Q.J → J86.Cell L Q.J → ℂ

namespace Rates

def one (R : Rates Q α) (B : J86.Book L Q.J α) (S : Scope α) : ℝ :=
  S.mean Q.ℙ (fun a ω => rate B a (R.l a ω))

def two (R : Rates Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (f : Link L → HI.Site L → ℝ) : ℝ :=
  S.mean Q.ℙ (fun a ω => lv B a f (R.l_v a ω))

def four (R : Rates Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (f : Link L → HI.Site L → ℝ) : ℝ :=
  S.mean Q.ℙ (fun a ω => lvv B a f (R.l_vv a ω))

/-- Local inputs only. m compensates for coefficient normalization,
layers or any fixed multiplicity outside the displayed sums. -/
structure Valid (R : Rates Q α) (B : J86.Book L Q.J α)
    (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (m : ℝ) : Prop where
  l : ∀ a, ∀ i ∈ legs B a,
    Fixed Q f d ![i,i] (m * B.mass a) (fun ω => R.l a ω i)
  lv : ∀ a, ∀ i ∈ legs B a, ∀ x ∈ B.X a,
    Fixed Q f d ![i] (m * B.mass a) (fun ω => R.l_v a ω i x)
  lvv : ∀ a, ∀ i ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
    AEStronglyMeasurable (fun ω => R.l_vv a ω i x y) Q.ℙ ∧
    ∀ᵐ ω ∂Q.ℙ, ‖R.l_vv a ω i x y‖ ≤ m * B.mass a

variable {R : Rates Q α} [IsProbabilityMeasure Q.ℙ]

theorem Valid.bounds (h : R.Valid B f d m) (S : Scope α) (h8 : B.H8 6 δ)
    (hg : Control Q f d g) (hl : LeftVersion Q)
    (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F) :
    |R.one B S| ≤ m * δ * budget Q g ∧
    |R.two B S f| ≤ (16*m*F) * δ * (2*(Nn L*Q.J) + budget Q g) ∧
    |R.four B S f| ≤ (64*m*F^2) * δ * (2*(Nn L*Q.J)) := by
  have h1 := ((rate_charge hg hl hm h.l).sum_mean (h8.mono (by norm_num)) S).2
  have h2 := ((lv_charge hg hl hm hF hf h.lv).sum_mean (h8.mono (by norm_num)) S).2
  have h4 := ((lvv_charge hm hF hf h.lvv).sum_mean h8 S).2
  rw [Weight.mixed_cost] at h2
  rw [Weight.ones_cost] at h4
  exact ⟨h1,h2,h4⟩

/-- The independent bound on (iii) is used here. No bare estimate on
A is assumed. The effective identity and matrix bound must be supplied
for the same signed third derivative exact3. -/
theorem Valid.second (h : R.Valid B f d m) (S : Scope α) (h8 : B.H8 6 δ)
    (hg : Control Q f d g) (hl : LeftVersion Q)
    (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hT : 0 ≤ T) (hJ : (Q.J : ℝ) ≤ T * β) (hd : 0 ≤ δ)
    (hM : Nn L * β ≤ M) (hb : budget Q g ≤ H * M)
    (hK : 0 ≤ K) (h3 : |iii| ≤ K * δ * (Nn L * β))
    {A : ℝ} (he : A + R.one B S + R.two B S f + iii + R.four B S f - exact3 ≤ η)
    (hc : exact3 ≤ C * M) (hu : 0 ≤ U) (hη : η ≤ U * (Nn L * β)) :
    A ≤ ((C + U) + rateC m F T H K * δ) * M := by
  obtain ⟨h1,h2,h4⟩ := h.bounds S h8 hg hl hm hF hf
  have hj : Nn L * Q.J ≤ T * (Nn L * β) :=
    (mul_le_mul_of_nonneg_left hJ (show 0 ≤ Nn L by unfold Nn; positivity)).trans
      (le_of_eq (by ring))
  exact h19_absorb hm hF hT hK hd hM hj hb h1 h2 h3 h4 he hc hu hη

end Rates

/-- Inputs for the first inequality in one package. All are per
point and refer to a prescribed set of deterministic samples. -/
structure FirstData (Q : HR.Path L) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ)
    (w : Link L → ℝ) (H P E δ : ℝ) where
  q : Index Q → ℝ
  e : Index Q → ℝ
  sample : Samples Q f d w q e
  h18 : ∀ k : Fin Q.J, H18Cell Q f d k H
  h20 : ∀ k : Fin Q.J, ∑ i, q (i,k) ≤ P * δ * Nn L
  residual : ∑ z, e z ≤ E * (Nn L * Q.J)
  nonneg : 0 ≤ ∑ i, w i

/-- First and second H19 estimates on the same law and the same
majorants. The only term outside the small factor in the second estimate
is C+U. H18's exponent-dependent constant H occurs inside firstC. -/
theorem FirstData.both {p : Pt} {D : Local} {Q : HR.Path p.L}
    [IsProbabilityMeasure Q.ℙ] {f : Link p.L → HI.Site p.L → ℝ}
    {d : Link p.L → ℝ} {B : J86.Book p.L Q.J α}
    {P E : ℝ} {R : Rates Q α} {ev : Events Q ι}
    (info : FirstData Q f d (exactMoment D p f d) H P E δ)
    (hs : R.Valid B f d m) (S : Scope α) (h8 : B.H8 6 δ)
    (hl : LeftVersion Q) (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hT : 0 ≤ T) (hJ : (Q.J : ℝ) ≤ T * p.β) (hb : 0 ≤ p.β)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) (hH : 0 ≤ H) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (h3 : |iii| ≤ K * δ * (Nn p.L * p.β))
    (he : ev.A f d + R.one B S + R.two B S f + iii + R.four B S f - exact3 ≤ η)
    (hc : exact3 ≤ C * MM D p f d) (hu : 0 ≤ U) (hη : η ≤ U * (Nn p.L * p.β)) :
    ∃ g, Control Q f d g ∧ budget Q g ≤ firstC T E P H * MM D p f d ∧
      ev.A f d ≤ ((C + U) + rateC m F T (firstC T E P H) K * δ) * MM D p f d := by
  obtain ⟨g,hg,hb'⟩ := info.sample.first hH info.h18 hP info.h20 hE info.residual hJ hd1 info.nonneg
  have hv : Nn p.L * p.β ≤ MM D p f d := le_add_of_nonneg_right (mul_nonneg hb info.nonneg)
  exact ⟨g,hg,hb',hs.second S h8 hg hl hm hF hf hT hJ hd hv hb' hK h3 he hc hu hη⟩

end FH.J86S
#print axioms FH.J86S.Rates.Valid.bounds
#print axioms FH.J86S.Rates.Valid.second
#print axioms FH.J86S.FirstData.both
