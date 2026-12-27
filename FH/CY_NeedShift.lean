/-
INPUT, owned by the TT_ files: translation of the stage potentials on the torus, across both seams.
NeedShift is the exact form used by the fields topBr (rate 0, field 0) and trace (rate g, field y).
Proved here: it gives Energy, and it follows from the one-cube statement Turn.
A real history may contain a free move with one end in X; the shown history has a prescribed unit
there. The relation FH.RiskH.Edge.Look is the correct one, not Shw, for the real history.
-/
import FH.CY_HTurn
open MeasureTheory
noncomputable section
namespace FH.CY.GT
open FH.R6 FH.C FH.HI FH.PA
open FH.CN (ChT)
open FHG (Fix3 Par Thr)
open FHGR.U (Adm3)
variable [FHGR.U.Item3]

/-- INPUT. The regrouped torus potential at every mark-free support, in any position, is the prefix
at the lifted history. -/
def NeedShift (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ), 0 ≤ g → g ≤ 1 →
  ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k →
  ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J →
    200*FHG.Rj F q k ≤ d → 200*FHG.Rj F q k ≤ J →
    Exposed (Pm' D F q μ m) g y.hor y (stB D b cst F q μ m d J y.hor g k).1
      (prefB D b cst F q μ m k y g)

theorem need_of_turn {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF}
    {t1 t3 t5 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h3 : ChT D b cst t3)
    (h5 : Turn D b cst t5) : ∃ t, NeedShift D b cst t :=
  energy_at hD h1 h3 h5

theorem energy_of_need {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF}
    {t1 t : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h : NeedShift D b cst t) :
    ∃ t, Energy D b cst t := by
  obtain ⟨Cv,_,h1⟩ := h1
  refine ⟨fun F => (t F).sup (t1 F),?_⟩
  intro F hF hτ q hq μ m k d J _ _ hor ed eJ hd hJ
  obtain ⟨C4,-,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok,_,_⟩,_⟩,_⟩ := h1 q hq.right
  have hR : 1 ≤ q.R₀ := ((Real.one_le_exp (by positivity)).trans hq.right.r).trans hq.right.R.1
  exact h F hF hτ q hq.left μ m k (zeroAxis hor) 0 le_rfl zero_le_one
    (by rw [zero_cx]; simpa only [FH.R6.CN.cx_zero] using FH.R6.CN.cx_zero_le ok hR k) d J ed eJ hd hJ

#print axioms need_of_turn
#print axioms energy_of_need
end FH.CY.GT
