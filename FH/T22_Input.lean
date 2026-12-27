import FH.T22_Contradiction
import FH.V22_Floor
import FH.V22_Extract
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

/- The dyadic comparison uses the unbounded-i S-prior and F.21's revised marked rule. -/
def Comparison (rk : RankRule) (Y : Fixd) (cq Cq : ℝ) :=
  ∃ t, ∀ cs, FH.U.Sqv rk Y t cs →
    ∀ q, QOk q cq Cq → FH.U.GAt Y cs q → MarkedAt rk Y cs q

structure Input (rk : RankRule) (X : FHG.Fix3) (Cs ps kmax cq Cq η N C : ℝ) : Prop where
  frame : X.Ok
  basic : FixOk (XF X Cs ps)
  rank : FH.RankOk rk
  measure : FH.U.MeasOk rk
  caps : FH.U.Need_CapsNear rk (XF X Cs ps)
  max : (b₀:ℝ)/2 ≤ kmax
  drifts : FH.U.X.F_6 rk (XF X Cs ps)
  compare : Comparison rk (XF X Cs ps) cq Cq
  test : ConstantPressure rk X Cs ps
  mom : Moments rk X Cs ps
  sample : Edges rk (XF X Cs ps) kmax cq Cq
  norm : 0 < N
  compact : Extract (XF X Cs ps).P₀.σ N
  strength : 0 < C
  gain : FHE.Gain C η (Cq/cq)
  good : Good (XF X Cs ps) η (energyCost (Cq/cq) N (XF X Cs ps).d η C)

end FH.T22
