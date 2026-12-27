/-
FH.Short17_Tight. Short time intervals and spatial blocks. Count ordinary moves by the positive endpoint of their undirected bond.
-/
import FH.Short17_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal

def Tight (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => ∑' z : Cell,
      if N (cs n) / 64 < count (N (cs n)) fl z then
        er ((count (N (cs n)) fl z : ℝ) * Real.log (count (N (cs n)) fl z)) else 0) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n))
end FH.Short17
