/-
RQ_Tie. The hypothesis `V84KW.NeedTie` of group C of H.13 (modules Q84_*, V84*), for all constants, from the same open statement `RQ.JetOpen` as `RQ.needWinU_of`.
So `JetExact` enters H.13 through ONE statement.
-/
import FH.RQ_Win
import FH.V84K_Wire
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ
open Classical FH.PA FH.R6 FH.HI FH.AR FH.C FH.W13
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.C86Q.Wire (Call le2)

set_option maxHeartbeats 2000000 in
theorem needTie_of [FHGR.U.Item3] {D : Local} (hD : D.Good) (H : JetOpen D) {rk : FHG.RankRule} {b : SBas D} {cst : CstF} {hor : Bool}
    {Cf : ℝ → ℝ} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : FH.V84KW.NeedTie rk b cst hor := by
  intro c₀ Cβ hc hcC A hA F hF hτ
  let R : Cst → ℝ := fun c => if hc : c.Ok then (H c hc A hA).choose else 0
  obtain ⟨tn, hn⟩ := cn_call hD (b := b) h1 hF hτ
  refine ⟨tn.sup ⟨0, fun a l r e => R (cst F a l r e), 1, one_pos⟩, fun q => ⟨0, fun ε ok L _ _ μ m n _ h => ?_⟩⟩
  have hC := hn _ ok.left μ m L NeZero.one_le h.ini h.sub
  have hc : (cq cst F q).Ok := h.cstOk
  have r : R (cq cst F q) ≤ q.R₀ := ok.right.R.2
  simp only [R, dif_pos hc] at r
  have mu : |(Pm' D F { q with ε := ε } μ m).μ| ≤ 1 := h.mu
  obtain ⟨j0, j1⟩ := (H _ hc A hA).choose_spec
  exact FH.W14.Final.jtie3 (P := Pm' D F { q with ε := ε } μ m) (μ := μ) (hor := hor) (j0 _ r) j1 r hD ok.left.e.1 h.even h.four hτ rfl mu hC
    (le2 h.four) h.early

theorem needTieU_of (hor : Bool) (H : ∀ D : Local, D.Good → JetOpen D) :
    FH.C86Q.Final.ForAll fun I D hD cst => @FH.V84KW.NeedTie I D FH.RZ.RK (FH.RZ.bs hD) cst hor :=
  ⟨fun _ => 0, fun T D hD cst S K ru => by
    letI := FH.R5.item3 T
    obtain ⟨t, h1, -⟩ := S.cb
    exact needTie_of hD (H D hD) h1⟩
#print axioms needTieU_of
end FH.RQ
