import FH.S22_Series
import FH.FR_Cite2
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

def levy (c : Case) (u : ℝ) (j : ℕ) (v : ℝ) : ℝ≥0∞ :=
  er (((2:ℝ)^j)^c.P.σ / TT c.P c.H u) *
    er ((u/2^j)^3 * hfun (|v|/(u/2^j)^2))

def piece (rk : RankRule) (c : Case) (h : MHist) (V : Box) (j : ℕ) (tile : Tile) :=
  levy c V.s j (Fc rk c.P h V tile)

def levels (c : Case) (u t : ℝ) :=
  (Finset.range (lastLevel c.P.B u + 1)).filter (fun j => (1/2:ℝ)^j ≤ t)

theorem levels_eq (rk : RankRule) (c : Case) (t : ℝ) (h : MHist) (V : Box) (p : 0 < V.s) :
    er (trace rk c t h V) = ∑ j ∈ levels c V.s t, ∑ T ∈ tilesAt j, piece rk c h V j T := by
  have a := amp_pos c.P c.H p
  refine (trace_levels (rk:=rk) c t h V p (by unfold TT;positivity)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold FH.er
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => mul_nonneg (by positivity) (hfun_nonneg _)),
    Finset.mul_sum]
  rfl

theorem targets (c : Case) (u : ℝ) (n : ℕ) :
    levels c u 1 ⊆ Finset.range n ∪ levels c u (V22.width n) := by
  intro j h
  by_cases t : j < n
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr t)
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,?_⟩)
  rw [V22.width,one_div,inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by norm_num) (le_of_not_gt t))

#print axioms levels_eq
#print axioms targets
end FH.S22
