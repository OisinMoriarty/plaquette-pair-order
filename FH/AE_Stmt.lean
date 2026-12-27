/-
The fixed-phase patch statement.
-/
import FH.P12_Frame
import FH.SH_BShift
import FH.Fin_Tiles
import FH.F_Cite4
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

def PatchEmbedding : Prop := ∀ (ph : Phase) (x : V3) (u : ℝ) (j : ℕ) (T : Tile), 256 ≤ u/2^j → T ∈ tilesAt j →
  ∃ W : Panel, (∀ v, Fits W (cand ph x u v) T) ∧ W.Sized (u/2^j) ∧
    0 < W.along ∧ 0 < W.tall ∧ (W.along:ℝ) ≤ 2*(u/2^j) ∧ (W.tall:ℝ) ≤ 2*(u/2^j) ∧
    0 ≤ W.dt ∧ W.dt ≤ 2*(u/2^j)
end FH.QG.SH.MF.Tr.R12
