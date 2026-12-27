import FH.T22_Bridge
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

variable [FHGR.U.Item3] {D : FH.HI.Local}

def AllCompare (D : FH.HI.Local) (pref) :=
  ∀ (X : FHG.Fix3), FHGR.U.Adm3 X → X.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0,
    FH.T.U.StdAt (FH.P.modelP D pref) Cs ps →
    ∀ cq Cq, Comparison rule (XF X Cs ps) cq Cq

def AllEdges (D : FH.HI.Local) (pref) :=
  ∀ (X : FHG.Fix3), FHGR.U.Adm3 X → X.X.P₀.τ = D.τ → ∀ Cs > 0, ∀ ps > 0,
    FH.T.U.StdAt (FH.P.modelP D pref) Cs ps → 96/X.X.d ≤ X.X.P₀.K →
    ∀ kmax, 4*(X.X.P₀.B:ℝ)+4*b₀ ≤ kmax →
    ∀ cq Cq, Edges rule (XF X Cs ps) kmax cq Cq

def Item (D : FH.HI.Local) (pref) :=
  ∀ cq Cq : ℝ, 0 < cq → ∃ η > 0, ∃ Kt : FHG.Fixd → ℝ,
    ∀ (X : FHG.Fix3), FHGR.U.Adm3 X → X.X.P₀.τ = D.τ → X.X.η₀ ≤ η →
    Kt (FH.T.U.R3G.preK X.X) ≤ X.X.P₀.K → ∀ Cs > 0, ∀ ps > 0,
    FH.T.U.StdAt (FH.P.modelP D pref) Cs ps →
    ∀ kmax, 4*(X.X.P₀.B:ℝ)+4*b₀ ≤ kmax →
    FH.U.X.Core_F22 rule (XF X Cs ps) kmax cq Cq

theorem join (hD : D.Good) (pref) (cmp : AllCompare D pref)
    (ed : AllEdges D pref) (gain : FHE.V16.Interior) : Item D pref := by
  intro cq Cq v
  have a := (one_le_div v).mpr (le_max_left cq Cq)
  obtain ⟨C,p,η,y,g⟩ := gain _ a
  obtain ⟨T,t⟩ := schedule (max cq Cq/cq) C η
  refine ⟨η/2,half_pos y,T,?_⟩
  intro X hf ht b k Cs hc ps hp st kmax hmax
  exact weaken (apply_at hD pref hf ht hc hp st hmax
    (cmp X hf ht Cs hc ps hp st _ _) (ed X hf ht Cs hc ps hp st (t _ (early_params hf.ok b) _ k).1 kmax hmax _ _) p g a
    (t _ (early_params hf.ok b) _ k))

#print axioms join
end FH.T22
