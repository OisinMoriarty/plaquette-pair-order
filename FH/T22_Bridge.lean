import FH.T22_Schedule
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

theorem weaken (h : FH.U.X.Core_F22 rk Y kmax cq (max cq Cq)) :
    FH.U.X.Core_F22 rk Y kmax cq Cq := by
  obtain ⟨D,f⟩ := h
  refine ⟨D,?_⟩
  intro c w e q ℓ hn s g t b l d x a y
  have v : QOk q cq (max cq Cq) :=
    ⟨d.1,d.2.1,fun z => ⟨(d.2.2 z).1,(d.2.2 z).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))⟩⟩
  exact f c w e q ℓ hn s g t b l v x a y

theorem apply_at [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps)
    (hmax : 4 * (X.X.P₀.B : ℝ) + 4 * b₀ ≤ kmax)
    (cmp : Comparison rule (XF X Cs ps) cq Cq)
    (ed : Edges rule (XF X Cs ps) kmax cq Cq)
    (p : 0 < C) (g : FHE.Gain C η (Cq/cq)) (y : 1 ≤ Cq/cq)
    (z : ReadyAt (FH.T.U.R3G.preK X.X) (Cq/cq) C η X.X.P₀.K) :
    FH.U.X.Core_F22 rule (XF X Cs ps) kmax cq Cq := by
  obtain ⟨a,N,u,b,t⟩ := z
  have d := hf.ok.x.dd.1
  have v : 0 < Cq/cq := by linarith
  exact model hD pref hf ht hc hp st hmax cmp ed u b p g
    ⟨a,by unfold energyCost;positivity,t⟩

#print axioms apply_at
end FH.T22
