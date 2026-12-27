/- Compatibility of the palette, period, constants, and side thresholds.
   No analytic assertion of Part D is assumed. -/
import FH.R8_D
import FH.R8_Cst
import FH.DR_Sat2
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


def slotCount (B : ℕ) := 2*(B^2 + 16)
def paletteD (B : ℕ) := DR.mkPal (slotCount B) (1 / (4 * (slotCount B + 1))) (by positivity)

lemma palD (hF : Itm T F) :
    (paletteD F.X.P₀.B).Fits F.X.P₀.B ∧
      2 * (F.X.P₀.B^2 + 16) ≤ (paletteD F.X.P₀.B).N := by
  refine ⟨DR.mkPal_fits _ _ ?_,le_rfl⟩
  obtain ⟨i,hi⟩ := hF.Bdy
  rw [hi]
  unfold b₀
  exact Nat.succ_le_of_lt (by positivity)

theorem compatibleD (ht : T.Ok) (hF : Itm T F) (Cs ps : ℝ)
    (cp : 0 ≤ Cp) (hs : 10 ≤ sep) (str : ℝ) :
    let X := XF F Cs ps
    let c := dcK T F Cs ps Cp sep str
    let P := paletteD X.P₀.B
    P.Fits X.P₀.B ∧ slotCount X.P₀.B ≤ P.N ∧ Fit T F c ∧
      (∃ qP, CPis c qP) ∧ KOk X.P₀ c c.k₀ ∧
      ∃ Dx, ∀ k, KOk X.P₀ c k → CompatP X (c.kk k) Dx Cp := by
  intro X c P
  obtain ⟨f,n⟩ := palD hF
  obtain ⟨fit,d₁,cg,cm,mp,per⟩ := FH.K.dcK_ok ht hF Cs ps Cp hs str
  obtain ⟨Dx,hx,small⟩ := df0_exists X.Cst
  refine ⟨f,n,fit,per,le_rfl,Dx,fun k hk =>
    ⟨⟨cg,cm,?_,{ d₁ with k0 := hk },hx,small⟩,mp⟩⟩
  exact (le_add_of_nonneg_right cp).trans mp

theorem thresholdD (F : Fix3) (t t' : Thr) (D : ℝ) :
    ∃ q : Par, q.Ok F (t.sup t') ∧ D ≤ q.Df :=
  let ⟨q,o⟩ := Par.exists_ok (F:=F) ((t.sup t').sup (tDf D))
  ⟨q,o.left,o.right.Df.1⟩

end FH.R8
#print axioms FH.R8.compatibleD
#print axioms FH.R8.thresholdD
