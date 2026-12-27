/-
Item estimates in CovItems variables. Connected values are computed
from the supplied fixed-label contractions. The bound does not assume
an item inequality or the probed expansion.
-/
import FH.J86S_H19
open MeasureTheory FH.HI FH.HR
noncomputable section
namespace FH.J86S

variable {α ι : Type*} {L : ℕ} [NeZero L] {Q : HR.Path L}
    {B : J86.Book L Q.J α} {ev : Events Q ι}
    {f : Link L → HI.Site L → ℝ} {d : Link L → ℝ}
    {g : Index Q → Q.Ω → ℝ} {m F T δ β : ℝ}

structure Connected (Q : HR.Path L) (α : Type*) where
  aa : α → Q.Ω → Index Q → Index Q → ℂ
  aav : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → ℂ
  mirror : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → ℂ
  aavv : α → Q.Ω → Index Q → Index Q → J86.Cell L Q.J → J86.Cell L Q.J → ℂ

namespace Connected

def one (R : Connected Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (ev : Events Q ι) (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) : ℝ :=
  ev.bareTotal f d + S.mean Q.ℙ (fun a ω => J86S.aa B a (R.aa a ω))

def seven (R : Connected Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (f : Link L → HI.Site L → ℝ) : ℝ :=
  S.mean Q.ℙ (fun a ω => J86S.aav B a f (R.aav a ω))

def eight (R : Connected Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (f : Link L → HI.Site L → ℝ) : ℝ :=
  S.mean Q.ℙ (fun a ω => J86S.aavMirror B a f (R.mirror a ω))

def eleven (R : Connected Q α) (B : J86.Book L Q.J α) (S : Scope α)
    (f : Link L → HI.Site L → ℝ) : ℝ :=
  S.mean Q.ℙ (fun a ω => J86S.aavv B a f (R.aavv a ω))

structure Valid (R : Connected Q α) (B : J86.Book L Q.J α)
    (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ) (m : ℝ) : Prop where
  aa : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a,
    Fixed Q f d ![i,j] (m * B.mass a) (fun ω => R.aa a ω i j)
  aav : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a,
    Fixed Q f d ![j] (m * B.mass a) (fun ω => R.aav a ω i j x)
  mirror : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ y ∈ B.X a,
    Fixed Q f d ![i] (m * B.mass a) (fun ω => R.mirror a ω i j y)
  aavv : ∀ a, ∀ i ∈ legs B a, ∀ j ∈ legs B a, ∀ x ∈ B.X a, ∀ y ∈ B.X a,
    AEStronglyMeasurable (fun ω => R.aavv a ω i j x y) Q.ℙ ∧
    ∀ᵐ ω ∂Q.ℙ, ‖R.aavv a ω i j x y‖ ≤ m * B.mass a

variable {R : Connected Q α} [IsProbabilityMeasure Q.ℙ]

theorem Valid.raw (h : R.Valid B f d m) (S : Scope α) (h8 : B.H8 9 δ)
    (hg : Control Q f d g) (hl : LeftVersion Q)
    (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hu : ev.Bounded) (ha : ∀ z, Integrable (ev.square f d z) Q.ℙ)
    (hmeas : ∀ z, AEStronglyMeasurable (ev.bare f d z) Q.ℙ) :
    R.one B S ev f d ≤ 4 * ev.A f d + (16*m) * δ * budget Q g ∧
    |R.seven B S f| ≤ (128*m*F) * δ * (2*(Nn L*Q.J) + budget Q g) ∧
    |R.eight B S f| ≤ (128*m*F) * δ * (2*(Nn L*Q.J) + budget Q g) ∧
    |R.eleven B S f| ≤ (1024*m*F^2) * δ * (2*(Nn L*Q.J)) := by
  have h1 := ((aa_charge hg hl hm h.aa).sum_mean (h8.mono (by norm_num)) S).2
  have h7 := ((aav_charge hg hl hm hF hf h.aav).sum_mean (h8.mono (by norm_num)) S).2
  have h8' := ((aavMirror_charge hg hl hm hF hf h.mirror).sum_mean (h8.mono (by norm_num)) S).2
  have h11 := ((aavv_charge hm hF hf h.aavv).sum_mean h8 S).2
  rw [Weight.mixed_cost] at h7 h8'
  rw [Weight.ones_cost] at h11
  exact ⟨add_le_add (ev.bare_le f d hu ha hmeas).2 (le_trans (le_abs_self _) h1),
    h7,h8',h11⟩

/-- A single pre-R₀ constant without a factor growing with Q.J. -/
theorem Valid.items (h : R.Valid B f d m) (S : Scope α) (h8 : B.H8 9 δ)
    (hg : Control Q f d g) (hl : LeftVersion Q)
    (hm : 0 ≤ m) (hF : 0 ≤ F) (hf : ∀ i x, |f i x| ≤ F)
    (hT : 0 ≤ T) (hJ : (Q.J : ℝ) ≤ T * β) (hb : 0 ≤ β) (hd : 0 ≤ δ)
    (hu : ev.Bounded) (ha : ∀ z, Integrable (ev.square f d z) Q.ℙ)
    (hmeas : ∀ z, AEStronglyMeasurable (ev.bare f d z) Q.ℙ) :
    R.one B S ev f d ≤ 4 * ev.A f d + linkedC m F T * δ * budget Q g ∧
    R.seven B S f ≤ linkedC m F T * δ * (Nn L*β + budget Q g) ∧
    R.eight B S f ≤ linkedC m F T * δ * (Nn L*β + budget Q g) ∧
    R.eleven B S f ≤ linkedC m F T * δ * (Nn L*β + budget Q g) := by
  obtain ⟨h1,h7,h8',h11⟩ := h.raw S h8 hg hl hm hF hf hu ha hmeas
  have hN : 0 ≤ Nn L := by unfold Nn; positivity
  have hj : Nn L * Q.J ≤ T * (Nn L * β) :=
    (mul_le_mul_of_nonneg_left hJ hN).trans (le_of_eq (by ring))
  obtain ⟨a,b,c⟩ := linkedC_bounds hm hF hT hd (mul_nonneg hN hb) (budget_nonneg Q g) hj
  exact ⟨h1.trans (add_le_add le_rfl a),
    (le_abs_self _).trans (h7.trans b), (le_abs_self _).trans (h8'.trans b),
    (le_abs_self _).trans (h11.trans c)⟩

end Connected
end FH.J86S
#print axioms FH.J86S.Connected.Valid.raw
#print axioms FH.J86S.Connected.Valid.items
