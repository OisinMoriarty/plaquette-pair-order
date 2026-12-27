import FH.T22_Model
import FH.R3_Gen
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

def Early (W : FHG.Fixd) (η : ℝ) :=
  0 < W.P₀.σ ∧ W.P₀.σ < 1 ∧ 0 < 2*W.P₀.γ-1+η

def ReadyAt (W : FHG.Fixd) (ω C η K : ℝ) :=
  96/W.d ≤ K ∧ ∃ N > 0, Extract W.P₀.σ N ∧
    Fund W.P₀.γ W.P₀.σ η (energyCost ω N W.d η C) K

theorem schedule (ω C η : ℝ) : ∃ T : FHG.Fixd → ℝ,
    ∀ W : FHG.Fixd, Early W η → ∀ K : ℝ, T W ≤ K → ReadyAt W ω C η K := by
  have h (W : FHG.Fixd) : ∃ t : ℝ,
      Early W η → ∀ K : ℝ, t ≤ K → ReadyAt W ω C η K := by
    by_cases g : Early W η
    swap
    · exact ⟨0,fun y => (g y).elim⟩
    obtain ⟨N,p,x⟩ := V22.extract g.1 g.2.1
    obtain ⟨t,r⟩ := eventually_atTop.mp
      (fund_large g.2.2 g.2.1 (energyCost ω N W.d η C))
    exact ⟨Max.max (96/W.d) t,fun _ K e =>
      ⟨(le_max_left ..).trans e,N,p,x,r K ((le_max_right ..).trans e)⟩⟩
  choose T hT using h
  exact ⟨T,hT⟩

theorem early_params (h : X.Ok) (b : X.X.η₀ ≤ η/2) :
    Early (FH.T.U.R3G.preK X.X) η := by
  have r := XF_ok h (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
  refine ⟨r.g11.1,sigma r,?_⟩
  change 0 < 2*X.X.P₀.γ-1+η
  linarith [h.x.g1,h.x.pos.2.2.1]

#print axioms schedule
#print axioms early_params
end FH.T22
