/-
H19(iii) from count packets at fixed link-cells. A measurable bare
part and one admissible correction per label are sufficient.
-/
import FH.J86S_Density
import FH.J86E_Variable

open MeasureTheory FH.HI FH.HR FH.J86
noncomputable section
namespace FH.J86S

variable {α γ : Type*} {L : ℕ} [NeZero L] {Q : HR.Path L}
   {B : J86.Book L Q.J α} {R : J86.Book L Q.J γ}
   {f : Link L → HI.Site L → ℝ}
   {A C δ D K T V β : ℝ} {W : J86.E.Shifts Q.J}

def Scope.uses (S : Scope γ) (a : γ) : Prop :=
  match S with
  | .finite s => a ∈ s
  | .series _ => True

structure Third (Q : HR.Path L) (γ : Type*) where
  X : J86.E.Single L Q.J Q.Ω ℂ
  Z : γ → J86.E.Single L Q.J Q.Ω ℂ

namespace Third

def value (Y : Third Q γ) (S : Scope γ) : Q.Ω → ℂ :=
  J86.E.thirdValue Y.X (fun k i => S.sum (fun a => Y.Z a k i))

def mean (Y : Third Q γ) (S : Scope γ) : ℝ :=
  ∫ ω, (Y.value S ω).re ∂Q.ℙ

/-- Only the labels retained by S need a representation. -/
structure Valid (Y : Third Q γ) (S : Scope γ) (B : J86.Book L Q.J α)
    (R : J86.Book L Q.J γ) (f : Link L → HI.Site L → ℝ)
    (A D : ℝ) (W : J86.E.Shifts Q.J) : Prop where
  bareMeas : ∀ k i, AEStronglyMeasurable (Y.X k i) Q.ℙ
  bare : ∀ k i, ∀ᵐ ω ∂Q.ℙ, J86.E.Packet (J86.E.Sample B f A W k k i i)
    (J86.E.count Q i k ω) (Y.X k i ω)
  corrMeas : ∀ a, S.uses a → ∀ k i, AEStronglyMeasurable (Y.Z a k i) Q.ℙ
  corr : ∀ a, S.uses a → ∀ k i, ∀ᵐ ω ∂Q.ℙ, J86.E.LCorr R D a B f A W k i (Y.Z a k i ω)

variable {Y : Third Q γ} {S : Scope γ}

theorem Valid.raw (h : Y.Valid S B R f A D W)
    (data : J86.E.Data B f A C δ) (counts : J86.E.Counts Q K)
    (hD : 0 ≤ D) (hr : R.H8 0 δ) :
    J86.E.Estimate Q.ℙ (Y.value S)
      (J86.E.budget3 W.card (J86.E.c20 A C * δ * Nn L) D K δ Q.J) := by
  cases S with
  | finite s =>
    exact J86.E.third_finite data counts hD hr s (Z := Y.Z) h.bareMeas h.bare
      h.corrMeas h.corr
  | series hc =>
    letI : Countable γ := hc
    exact J86.E.third_all data counts hD hr (Z := Y.Z) h.bareMeas h.bare
      (fun a => h.corrMeas a trivial) (fun a => h.corr a trivial)

theorem Valid.bound (h : Y.Valid S B R f A D W)
    (data : J86.E.Data B f A C δ) (counts : J86.E.Counts Q K)
    (hD : 0 ≤ D) (hr : R.H8 0 δ) (hw : (W.card : ℝ) ≤ V) (hd : δ ≤ 1)
    (hJ : (Q.J : ℝ) ≤ T * β) :
    Integrable (Y.value S) Q.ℙ ∧
    |Y.mean S| ≤ J86.E.c3v V T A C D K * δ * (Nn L * β) := by
  have he := (h.raw data counts hD hr).third_scale_v (Nat.cast_nonneg _) hw
    data.mass hD counts.pos data.small hd hJ
  exact ⟨he.int,he.real_part.abs_integral⟩

end Third
end FH.J86S

#print axioms FH.J86S.Third.Valid.raw
#print axioms FH.J86S.Third.Valid.bound
