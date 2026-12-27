/-
FH.Short17_Stmt. Short time intervals and spatial blocks. Count ordinary moves by the positive endpoint of their undirected bond.
-/
import FH.SH_YCurrent
import FH.Hot8_F11
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal

def N (c : Case) : ℕ := ⌊c.D^c.P.σ⌋₊
def block (n : ℕ) (x : Site) (t : ℝ) : Cell :=
  ((x.1 / (n:ℤ), x.2 / (n:ℤ)), ⌊t * (n:ℝ)^2⌋)
def count (n : ℕ) (fl : FreeList) (z : Cell) : ℕ :=
  (Finset.univ.filter fun i : Fin fl.1 =>
    (fl.2.2 i).isPin = false ∧ block n (FH.QG.SH.MF.anchor (fl.2.2 i)) (fl.2.1 i) = z).card

def Crowd (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ L > 0, ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}, 256 ≤ Df0 → 0 < q →
    U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, (ws n).E rk (cs n) (fun fl => ∑' z : Cell,
      if N (cs n) < count (N (cs n)) fl z then
        er ((count (N (cs n)) fl z : ℝ) * Real.log (count (N (cs n)) fl z)) else 0) ≤
      er (L * (cs n).D ^ (2 * (cs n).P.δ) * (ws n).A (cs n) (gg n))
end FH.Short17
