/-
RQ_Close. Theorem 0.1 from FOUR open statements:
  StageU, IndepU   `W14.Final.StageP`, `W14.Final.IndepP` for every good D and admissible c, for R₀ above a threshold;
                   that of StageP depends on D, c; that of IndepP on D, c, A
  C3, C4           `Clause3`, `Clause4` at the call sites of h13 (group C of H.13 (modules Q84_*, V84*)), with the premises of `RZ.NeedH13`
Conditional: none of the four is proved here. `JetExact` is used through `StageU`, `IndepU` only.
-/
import FH.RQ_Tie
import FH.R17_All
import FH.V84K_WireItems
noncomputable section
namespace FH.RQ
open FH FH.HI FH.C
open FH.C86Q.Final (ForAll)

/-- **INPUT** -/
def StageU : Prop := ∀ D : Local, D.Good → ∀ c : Cst, c.Ok → ∃ R₁ : ℝ, ∀ R₀, R₁ ≤ R₀ → FH.W14.Final.StageP D c R₀
/-- **INPUT** -/
def IndepU : Prop := ∀ D : Local, D.Good → ∀ c : Cst, c.Ok → ∀ A : ℝ, 0 ≤ A → ∃ R₁ : ℝ, FH.W14.Final.IndepP D c A R₁
/-- **INPUT** (group C of H.13 (modules Q84_*, V84*)) -/
def C3U (hor : Bool) : Prop := ForAll fun I D hD cst => @FH.V84KW.NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor FH.V84KW.C3
/-- **INPUT** (group C of H.13 (modules Q84_*, V84*)) -/
def C4U (hor : Bool) : Prop := ForAll fun I D hD cst => @FH.V84KW.NeedAt I D FH.RZ.RK (FH.RZ.bs hD) cst hor FH.V84KW.C4

theorem jetOpen_all (h0 : StageU) (h1 : IndepU) (D : Local) (hD : D.Good) : JetOpen D :=
  fun c hc A hA => by
    obtain ⟨R₁, h0⟩ := h0 D hD c hc
    obtain ⟨R₂, h1⟩ := h1 D hD c hc A hA
    exact ⟨max R₁ R₂, fun R₀ h => h0 R₀ ((le_max_left _ _).trans h), fun R₀ h => h1 R₀ ((le_max_right _ _).trans h)⟩

/-- **`NeedWinU` from `StageP` and `IndepP`** -/
theorem needWinU_of_stage (hor : Bool) (h0 : StageU) (h1 : IndepU) : NeedWinU hor :=
  needWinU_of hor (needJetU_of hor (jetOpen_all h0 h1))

/-- **Theorem 0.1 from the four open statements** -/
theorem Theorem_0_1_of_four (hor : Bool) (h0 : StageU) (h1 : IndepU) (h3 : C3U hor) (h4 : C4U hor) : FH.A.Theorem_0_1 :=
  FH.R17.Theorem_0_1_of_win_field hor (needWinU_of_stage hor h0 h1)
    (FH.V84KW.needFieldU_of hor (needTieU_of hor (jetOpen_all h0 h1)) h3 h4)
#print axioms needWinU_of_stage
#print axioms Theorem_0_1_of_four
end FH.RQ
