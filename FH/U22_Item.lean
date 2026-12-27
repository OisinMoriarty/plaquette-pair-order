/- Theorem F.22 at the physical-model interface. -/
import FH.U22_All
import FH.E9_Link
noncomputable section
namespace FH.U22

theorem item [FHGR.U.Item3] {D : FH.HI.Local} (hD : D.Good) (pref) :
    ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ,
      ∀ X : FHG.Fix3, FHGR.U.Adm3 X → X.X.P₀.τ = D.τ → X.X.η₀ ≤ η →
      Kt (FH.T.U.R3G.preK X.X) ≤ X.X.P₀.K → ∀ Cs > 0, ∀ ps > 0,
      FH.T.U.StdAt (FH.P.modelP D pref) Cs ps →
      ∀ kmax, 4*(X.X.P₀.B:ℝ)+4*b₀ ≤ kmax →
      FH.U.X.Core_F22 (FH.W.rkF (FH.K.rkK b₀)) (FH.T.XF X Cs ps) kmax cq Cq :=
  FH.T22.of_edges hD pref (all_edges hD pref)

#print axioms item
end FH.U22
