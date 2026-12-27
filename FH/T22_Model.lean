import FH.T22_Coarse
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {c : Case} {w : Wit} {f : Flag}
    {h : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k d : ℕ}
    {q : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {X : FHG.Fix3} {Cs ps B L M N τ r ξ Z : ℝ} {l : FluxSys} {U : Ultrafilter Trial}

abbrev rule := FH.W.rkF (K.rkK b₀)

theorem model [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (hmax : 4 * (X.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax)
    (cmp : Comparison rule (XF X Cs ps) cq Cq)
    (ed : Edges rule (XF X Cs ps) kmax cq Cq)
    (hn : 0 < N) (x : Extract X.X.P₀.σ N)
    (p : 0 < C) (g : FHE.Gain C η (Cq/cq))
    (b : Good (XF X Cs ps) η (energyCost (Cq/cq) N X.X.d η C)) :
    FH.U.X.Core_F22 rule (XF X Cs ps) kmax cq Cq := by
  have rank : FH.RankOk rule := W.rankOk_of (K.rkK_ok b₀)
  have m : FH.U.MeasOk rule := K.measOk_of (K.rkK_M b₀)
  have k : (b₀:ℝ)/2 ≤ kmax := by
    linarith [Nat.cast_nonneg (α:=ℝ) X.X.P₀.B,Nat.cast_nonneg (α:=ℝ) b₀]
  have h : Input rule X Cs ps kmax cq Cq η N C :=
    ⟨hf.ok,XF_ok hf.ok hc hp,rank,m,W.need_CapsNear rank _,k,
     N8.f6 _ hD pref hf ht hc hp st,cmp,pressure m hD pref hf ht hc st,
     moments m hD pref hf ht hc st,ed,hn,x,p,g,b⟩
  exact controller hD pref hf ht hc hp st h.coarse

#print axioms model
end FH.T22
