import FH.U22_Boundary
import FH.P12_SideCost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}

def leftover (R : Patch) (L : ℕ) (A B σ u M V N : ℝ) :=
  R.r^2*(3*V) + 12*R.r*M + 4*R12.fee L*R.r*M +
    plainFee R A B σ V u N + R.r*(M+M)

theorem remainder (h : Honest μ H) (v : Data μ S (field H o) R.r δ A B σ)
    (x : Paid μ (fun fl => ((H.hist fl).M:ℝ)) V₀)
    (y : Paid μ (massBound H) M) (a : 0 < u) (b : u ≤ 1)
    (hv : (S.card:ℝ) ≤ N) (L : ℕ) :
    Paid μ (fun fl => ∑ p ∈ S, error R H o L fl p)
      (leftover R L A B σ u M V₀ N) := by
  have w := plain (bill v (h.sources_paid o x) a b (fun _ _ => R.m)) a hv
  have t := (Thin.mismatch_mass h y R o R.m S).cost
    (mul_le_mul_of_nonneg_right R.left (add_nonneg y.nn y.nn))
  have u₀ := ((Tr.Layer.fringePlus_tv h y x o R).add (R12.edge_variation y o L R)) S
  refine ((u₀.add w).add t).shrink ?_
  intro fl _
  simp only [error,Finset.sum_add_distrib]
  exact le_rfl

#print axioms remainder
end FH.U22
