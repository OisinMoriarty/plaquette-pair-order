/- F.22 on the actual rank, conditional only on its finite-level trace estimate. -/
import FH.V22_Coarse
import FH.I17_Item
import FH.U_B8
import FH.N8_Final
import FH.W_WF
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps : ℝ}

theorem controller [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (co : Coarse (FH.W.rkF (K.rkK b₀)) (XF X Cs ps) kmax cq Cq) :
    FH.U.X.Core_F22 (FH.W.rkF (K.rkK b₀)) (XF X Cs ps) kmax cq Cq := by
  have y := XF_ok hf.ok hc hp
  have m := K.measOk_of (K.rkK_M b₀)
  have b := K.rkK_ok b₀
  have f := FH.QG.SH.MF.Tr.R12.f12 b m hD pref hf ht hc hp st
  exact of_coarse y m (W.need_CapsNear (W.rankOk_of b) _)
    (N8.f6 _ hD pref hf ht hc hp st)
    (FH.U.F_17b_cite y m (FH.U.B_8_proof _ _ y) f) co

#print axioms controller
end FH.V22
