import FH.H22_Probe
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

theorem discount (h : V22.Selected rk cs ws es n U)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (f : V22.Regular cs) (u : FixOk Y) (s : Sign U ws σ)
    {ψ : Vec → ℝ} (y : FHE.Strict σ ℓ ψ) :
    ∀ᶠ v in (U : Filter V22.Trial),
      pins (ws v.1) v.2 (wallProbe (ws v.1).Q ψ) / M22.stock (cs v.1) ≤ dues Y cs ws v := by
  obtain ⟨L,l,ε,e,t,x⟩ := strict_window y
  filter_upwards [genuine h r,no_charge h,h.top.eventually (price_away r f u l.le e t),s]
    with v g a b i
  exact g.probe i x (b.imp_left a)

#print axioms discount
end FH.H22
