import FH.T22_Choice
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

theorem Input.coarse (h : Input rk X Cs ps kmax cq Cq η N C) :
    Coarse rk (XF X Cs ps) kmax cq Cq := by
  obtain ⟨D,f⟩ := slopes h.drifts h.caps
  obtain ⟨t,e⟩ := h.sample
  obtain ⟨m,p⟩ := h.compare
  let base := Max.max (Max.max 8192 D) (Max.max t m)
  have a : 8192 ≤ base := (le_max_left ..).trans (le_max_left ..)
  have b : D ≤ base := (le_max_right ..).trans (le_max_left ..)
  have u : t ≤ base := (le_max_left ..).trans (le_max_right ..)
  have d : m ≤ base := (le_max_right ..).trans (le_max_right ..)
  refine ⟨base,?_⟩
  intro cs ws es q q₀ ℓ md gg r n
  by_contra bad
  obtain ⟨s,hs,y⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  have r₁ := r.sub hs
  obtain ⟨v,hv,reg⟩ := r₁.regular h.frame
  have r₂ := r₁.sub hv
  obtain ⟨w,hw,l,x⟩ := h.compact r₂ h.basic rfl reg
  have r₃ := r₂.sub hw
  have k := p _ (r₃.at_threshold d).normal.sq q r₃.density r₃.sharp
  exact h.excludes r₃ a (reg.sub w) x k f b (e u r₃ (reg.sub w) n)
    (fun i => lt_of_not_ge (y (v (w i))))

#print axioms Input.coarse
end FH.T22
