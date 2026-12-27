import FH.S22_High
import FH.V22_Tests
import FH.V22_Controller
import FH.M22_Limit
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

structure Good (Y : Fixd) (η A : ℝ) : Prop where
  large : 96 / Y.d ≤ Y.P₀.K
  cost : 0 ≤ A
  fund : Fund Y.P₀.γ Y.P₀.σ η A Y.P₀.K

def Edges (rk : RankRule) (Y : Fixd) (kmax cq Cq : ℝ) :=
  ∃ t, ∀ {Df0 cs ws es q q₀ ℓ md gg}, t ≤ Df0 →
    V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg → V22.Regular cs →
    ∀ n, ∀ τ > 0, ∃ M, ∀ᶠ m in atTop,
      ∀ a : Sample rk (cs m) (ws m), ∀ u ∈ (es m).cnd.sides,
        ∃ d : ℕ, 0 < d ∧ (cs m).D / d ≤ M ∧ (d:ℝ) ≤ u ∧
          Fidelity rk (cs m) (ws m) a.mean (es m).x n d τ u

theorem gamma (h : FixOk Y) : 0 < Y.P₀.γ :=
  by linarith [h.g12.2.2,h.g11.1,h.g11.2.2.2.2.1]

theorem sigma (h : FixOk Y) : Y.P₀.σ < 1 :=
  by linarith [h.g11.2.1,gamma h]

#print axioms sigma
end FH.T22
