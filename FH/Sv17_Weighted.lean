/-
FH.Sv17_Weighted. Test 7 weighted excess controlled by one count. This is pointwise and independent of the phase law.
-/
import FH.Sv17_Cold
import FH.Sv17_Tail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}
variable {n : ℕ} {A v : ℝ}

theorem weighted {S : Finset Site} (h : MHist) (hf : ∀ i, (h.fl.2.2 i).ok S)
    (hw : WellFormed R (candRec rk h R)) (hc : R.IsCube) (hn : 256 ≤ (n:ℝ)) (hs : (n:ℝ) ≤ R.s)
    (hd : 0 ≤ D) (ha : 24*D ≤ A) (hv : 0 ≤ v) :
    ∑ T ∈ (allTiles n R).filter (fun T => T.width R ≤ v),
      T.width R * max 0 ((KP R (candRec rk h R) T : ℝ) - A*T.width R^2) ≤
      2*v*(scarce D rk h R).acts.length := by
  obtain ⟨w,no⟩ := ok_scarce (D:=D) h hw (candRec_added ..)
  refine le_trans (Finset.sum_le_sum ?_) (tail_weight hc.1 (by linarith) w no hv n)
  intro T ht
  have t := (Finset.mem_filter.mp ht).1
  have hn' : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have b := hn.trans (width_ge hn' hs t)
  exact mul_le_mul_of_nonneg_left
    (excess h hf hd b (mem_tilesAt.mp (mem_allTiles t).2).2.1 hc ha) (by linarith)

#print axioms weighted
end FH.Sv17
