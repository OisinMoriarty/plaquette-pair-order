/-
C.12(a) and the G.7 comparison under the retained paired bridge.
-/
import FH.Clip_NP_Track_Linears
import FH.Clip_NP_Track_Squares
import FH.E8_Eps
import FH.Y7_Item

noncomputable section
namespace FH.RiskH.NP.Track
section E
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17
open FHGR.U (Adm3 Inp SPrAll)
open FHGR.U.W (G_8S)
open FH.T.U (Eps2N)
open FH.P (modelP)
open FH.CN (ChT CstLC LCbrS)

theorem eps2 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local}, D.Good →
    ∀ {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → ChT D b cst t3 → SimplePath.Paired D b cst rk t4 →
    (modelP D (prefB D b cst)).Ok → G_8S rk (modelP D (prefB D b cst)) →
    Eps2N rk (modelP D (prefB D b cst)) := by
  obtain ⟨Cf,H⟩ := squares
  refine ⟨Cf,fun {_ D} hD {b cst rk t1 t3 t4} h1 h2 h3 h4 hM g8 => ?_⟩
  obtain ⟨t,hc⟩ := FH.CN.canB6_of hD h1 h3
  exact FH.E8.eps_of hM (fun F q μ Y g X w m => prefB_zero (D:=D) (b:=b) (cst:=cst) (F:=F) (q:=q)
    (μ:=μ) (m:=FH.P.mP D q.ε μ) Y g X w m) (H hD h1 h2 hc h4) g8

end E

open FH FH.C FH.R6 FH.HI FH.PA FH.P FHGR.U.W FH.CN
open FHG (Fix3 Thr)
open FH.T (pull)
local notation "kr" => FH.K.rkK FH.b₀
local notation "gr" => pull (FH.W.rkF kr)

open FH.Y7 (field orient)
theorem item : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local}, D.Good →
    ∀ {b : SBas D} {cst : CstF} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → CanB6 D b cst t3 → SimplePath.Paired D b cst gr t4 →
    PartBC kr (modelP D (prefB D b cst)) → FHGR.Pbd (modelP D (prefB D b cst)) →
    C13.Common gr (modelP D (prefB D b cst)) →
    FHGR.U.X.Cmp7 gr (modelP D (prefB D b cst)) := by
  obtain ⟨Cf,f⟩ := linears
  refine ⟨Cf,?_⟩
  intro _ D hD b cst t1 t3 t4 h1 lc can br bc pb co
  have inc := f hD h1 lc can br
  exact Gc7.item hD b cst bc pb (C13.cube hD h1 pb bc.c10 bc.pfx co)
    (field hD b cst (orient hD b cst) (field_c10y bc) inc)



end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.eps2
#print axioms FH.RiskH.NP.Track.item
