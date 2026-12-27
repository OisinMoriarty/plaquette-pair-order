/- The remaining Part D assertion follows from the standing model data.
   The palette has exactly two slots per required index. D.17′ uses
   the same phase average, thresholds and wall width as the main application. -/
import FH.J41_Select
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U FH.T.U.X FH.R5
open FH.K (dcK)
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf tDf)
variable {M : Model} {F : Fix3} {T : Tl} {Cs ps Cp sep str k Df0 : ℝ}
  {rk : RankRule} {h : HC} {t : Thr} {e2s s₀ d0 : ℝ}
  {A : PriorPreds} {G : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}
  {Φ : State → ℕ → MPot} {cper cp C : ℝ} {X : Fixd}


theorem partK8_proved [FHGR.U.Item3] {rk₀ : FH.B.RankRule}
    (model : Physical M) (ord : DT.Mirror.ModelChron M)
    (it : ∀ F, FHGR.U.Adm3 F → R5.Itm T F)
    (bc : FHGR.U.W.PartBC rk₀ M) (r : FHGR.U.X.RestG9 (pull (FH.W.rkF rk₀)) M)
    (core : FHGR.U.X.CoreX (pull (FH.W.rkF rk₀)) M) :
    PartK8 T M (FH.W.rkF rk₀) := by
  intro h
  obtain ⟨cp,hcp,e2,he2,h28⟩ := g28l_of (g14_core bc r core) h
  refine ⟨e2,he2,fun e2s _ he F hF hτ Cs hCs ps _ _ => ?_⟩
  obtain ⟨fit,slots⟩ := palD (it F hF)
  exact ⟨paletteD F.X.P₀.B,1,10,16,fit,slots,zero_le_one,le_rfl,by norm_num,le_rfl,
    d17_select model ord bc r h28 hcp he hF hτ hCs (by norm_num) le_rfl⟩

end FH.R8
#print axioms FH.R8.partK8_proved
