import FH.T22_Select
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

theorem clash (hm : FH.U.MeasOk rk) (hy : FixOk Y) (hD : 26 ≤ Df0)
    (rank : FH.RankOk rk) (cn : FH.U.Need_CapsNear rk Y) (hN : 0 < N)
    (hg : FHE.Gain C η (Cq/cq)) (hc : 0 < C)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) (v : V22.Regular cs)
    (x : V22.Trace cs ws l N)
    (h : Sharp rk Y cs ws es n U Z q (Cost q ℓ l).toReal) (p : 0 < ε)
    (s : ∀ᶠ a in (U : Filter Trial),
      Skip rk cs ws es n Y.d η (energyCost (Cq/cq) N Y.d η C) ε a) : False := by
  obtain ⟨J,j,f⟩ := H22.represented h r v hy rank cn x hm hD hN.le
  have k : R22.Represents cs ws U J := ⟨j.energy,f⟩
  obtain ⟨a,⟨e,t⟩,g⟩ := ((s.and h.selected.front).and (R22.complete h.toSeries k p)).exists
  exact t.not_ge (e (guard g (decay j hg hc hy.dd.1)))

#print axioms clash
end FH.T22
