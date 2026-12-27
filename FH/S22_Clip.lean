import FH.S22_Front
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

def clip (rk : RankRule) (c : Case) (h : MHist) (V : Box) (j : ℕ) (T : Tile) :=
  min 1 (2 * piece rk c h V j T)

theorem clipped (rk : RankRule) (c : Case) (h : MHist) (V : Box) (n : ℕ) (p : 0 < V.s) :
    front rk c n h V ≤ ∑ j ∈ Finset.range n, ∑ T ∈ tilesAt j, clip rk c h V j T := by
  unfold V22.front
  split
  swap
  · exact zero_le _
  rename_i s
  by_contra! t
  apply t.not_ge
  refine (early rk c h V p s).trans (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun T ht => ?_)
  have r : clip rk c h V j T < 1 := by
    refine lt_of_le_of_lt ?_ t
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) hj)
    exact Finset.single_le_sum (fun _ _ => zero_le _) ht
  unfold clip at *
  apply le_min _ le_rfl
  exact le_of_lt ((min_lt_iff.mp r).resolve_left (lt_irrefl _))

def bound (rk : RankRule) (c : Case) (w : Wit) (ξ η A ε : ℝ) (j : ℕ) (T : Tile)
    (h : MHist) (V : Box) :=
  if Guard c w ξ η A ε h.fl then clip rk c h V j T else 0

theorem mask_bound (rk : RankRule) (c : Case) (w : Wit) (ξ η A ε : ℝ)
    (h : MHist) (V : Box) (n : ℕ) (p : 0 < V.s) :
    masked rk c w ξ η A ε n h V ≤
      ∑ j ∈ Finset.range n, ∑ T ∈ tilesAt j, bound rk c w ξ η A ε j T h V := by
  by_cases a : Guard c w ξ η A ε h.fl
  · simp only [masked,bound,if_pos a];exact clipped _ _ _ _ _ p
  simp [masked,bound,a]

#print axioms mask_bound
end FH.S22
