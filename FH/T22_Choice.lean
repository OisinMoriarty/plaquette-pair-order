import FH.T22_Speed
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

theorem Input.excludes (h : Input rk X Cs ps kmax cq Cq η N C)
    (r : V22.Run rk (XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (z : 8192 ≤ Df0) (v : V22.Regular cs) (x : V22.Trace cs ws l N)
    (b : MarkedAt rk (XF X Cs ps) cs q)
    (s : Slopes rk (XF X Cs ps) D) (d : D ≤ Df0)
    (e : Ready rk cs ws es n) (u : Often rk cs ws es n) : False := by
  have f : 26 ≤ Df0 := by linarith
  obtain ⟨ε,p,g⟩ := skip h.frame h.basic h.measure h.good r v e
  obtain ⟨U,sel,k⟩ := r.select h.basic h.measure f v u g
  have step := r.step_tests h.frame h.basic h.measure h.test z b
  have lower := x.floors h.norm h.basic h.caps h.max s d r v
  have op := obeys_u h.basic r.normal.sq.old step lower
  obtain ⟨Z,a⟩ := M22.accounts h.frame h.basic h.measure h.mom (by linarith) r
  have y := sharp sel a op h.frame h.basic v r
  exact clash h.measure h.basic f h.rank h.caps h.norm h.gain h.strength r v x y p k

#print axioms Input.excludes
end FH.T22
