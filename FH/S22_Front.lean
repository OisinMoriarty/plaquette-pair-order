import FH.S22_Levels
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}
variable {τ : ℝ} {Y : Fixd} {P : Params}

theorem parts {A B : ℝ≥0∞} (p : 1 ≤ A+B) (v : B < er (1/2)) : 1 ≤ 2*A := by
  have h : (1 : ℝ≥0∞) = er (1/2) + er (1/2) := by
    rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have : er (1/2) ≤ A := by
    by_contra! a
    exact p.not_gt ((ENNReal.add_lt_add a v).trans_eq h.symm)
  rw [two_mul]
  exact h.le.trans (add_le_add this this)

theorem early (rk : RankRule) (c : Case) (h : MHist) (V : Box) (p : 0 < V.s)
    (s : 1 ≤ trR rk c 1 h V ∧ trR rk c (V22.width n) h V < er (1/2)) :
    1 ≤ ∑ j ∈ Finset.range n, ∑ T ∈ tilesAt j, 2 * piece rk c h V j T := by
  simp only [trR] at s
  split_ifs at s with t
  · simp at s
  unfold FH.er at s
  rw [levels_eq _ _ _ _ _ p, levels_eq _ _ _ _ _ p] at s
  simp only [←Finset.mul_sum]
  apply parts _ s.2
  refine s.1.trans ((Finset.sum_le_sum_of_subset (targets c V.s n)).trans ?_)
  exact (le_add_of_nonneg_right (zero_le _)).trans_eq Finset.sum_union_inter

#print axioms early
end FH.S22
