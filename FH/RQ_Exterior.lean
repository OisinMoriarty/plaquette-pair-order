/-
Review note for the field `lcb` (C12Bridge) at rate zero.
C12Bridge quantifies over all admitted exteriors, also at g = 0 over those with
free pins. For them the prefix has no term (prefTB is 0 if g = 0 and pinIn X h),
so its hypothesis (LC2) says nothing about the stage potential near such a pin,
while U.on (cells Q) still contains these terms. Not shown false.
The corrected statement is the existing `SimplePath.TestBridge` (exteriors which
are Fine g). Here: it is enough for the field `top`.
-/
import FH.Clip_NP_Track_C10
import FH.P84B_Terminal
noncomputable section
namespace RQ
open FH FH.HI FH.PA FH.P FH.R6
open FHG (Fix3 Thr)
open FHGR.U.W (TopStepS)

/-- the old field gives the corrected one -/
theorem test_of_all [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
    {t : Fix3 → Thr} (h : FH.CN.C12Bridge D b cst rk t) : FH.RiskH.NP.SimplePath.TestBridge D b cst rk t := by
  intro A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ hl k hk
  intro Q e _ h1 h2 h3 h4
  exact h A hA F hF hτ q hq hcl μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ hl k hk Q e h1 h2 h3 h4

/-- the field `top` from the corrected bridge -/
theorem top_of_test : ∃ C₀ : ℝ → ℝ, ∀ {T : FH.R5.Tl}, T.Ok → ∀ {Cf : ℝ → ℝ}, (∀ x, C₀ x ≤ Cf x) →
    ∀ {D : Local}, D.Good → ∀ {b : SBas D} {cst : CstF} {t : Fix3 → Thr},
    @CstB6 (FH.R5.item3 T) Cf D cst t → @FH.CN.CstLC (FH.R5.item3 T) D cst t →
    (∃ t, @FH.RiskH.NP.SimplePath.TestBridge (FH.R5.item3 T) D b cst
      (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) t) →
    @TopStepS (FH.R5.item3 T) (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀)))
      (modelP D (prefB D b cst)) := by
  obtain ⟨C,hC⟩ := FH.RiskH.NP.Track.c10_CN
  refine ⟨fun x => max (C x) (FH.R6.CN.C40 x),fun {T} hT {Cf} le {D} hD {b cst t} h₁ h₂ l => ?_⟩
  letI := FH.R5.item3 T
  have a : CstB6 C D cst t := FH.HY.CstB6.mono h₁ fun x => (le_max_left _ _).trans (le x)
  have c : CstB6 FH.R6.CN.C40 D cst t := FH.HY.CstB6.mono h₁ fun x => (le_max_right _ _).trans (le x)
  obtain ⟨t₃,h₃⟩ := FH.CT.cht hD b cst
  obtain ⟨_,l⟩ := l
  obtain ⟨t₄,h₄⟩ := FH.RiskH.NP.SimplePath.of_test hD c h₃ l
  exact P84T.top hT hD h₁ (hC hD a h₂ h₃ h₄)
end RQ
#print axioms RQ.test_of_all
#print axioms RQ.top_of_test
