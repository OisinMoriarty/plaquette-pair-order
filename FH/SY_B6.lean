/-
FH.SY_B6: the class of the path model (`inpC`) and Proposition C.10 for the definite prefix (`c10_B6`) WITHOUT the premises `KerJ`, `AdmJ`, which are theorems (FH.SY_Ker, FH.SY_Adm). Remaining: `CstB6` (exists: `cstB6_ex`), `CanB6` (C.11(d)), `LCbr6` (Lemma B.2 bridge). No axioms, no `sorry`.
-/
import FH.SY_Ker
import FH.SY_Adm
import FH.R6_OutB
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.SY
/-- **C.1, C.2, Input C.0 for `pmC`**: no premise on measurability -/
theorem inpC_SY [FHGR.U.Item3] {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : ∃ t2 : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t1 F) → q.Ok F (t2 F) →
    ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
      let P := Pm' D F q μ m; let c := cq cst F q; let F₀ := famC (F0B b q.ε P hor d J c.κ g)
      Mod6 (pmC d J P hor) (mGB d J) KiB (Spn F₀) g agB c c5 q.R₀ ∧ In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam q.R₀ 0) 14 F₀ := inpC hD h1 kerJ admJ
/-- **Proposition C.10 for the definite prefix** -/
theorem c10_SY : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CanB6 D b cst t3 → LCbr6 D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (FH.R6.prefB D b cst)) := by
  obtain ⟨Cf, h⟩ := c10_B6
  exact ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 h3 h4 => h hD h1 kerJ admJ h3 h4⟩
end FH.SY
#print axioms FH.SY.inpC_SY
#print axioms FH.SY.c10_SY
