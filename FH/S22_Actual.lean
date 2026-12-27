import FH.S22_Hybrid
import FH.P12_Phase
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

def Fidelity (rk : RankRule) (c : Case) (w : Wit) (μ : Mean) (X₀ : V3) (n d : ℕ)
    (τ u : ℝ) := ∀ ph j, j < n → ∀ tile ∈ tilesAt j, ∀ W₀ : R12.Panel,
      Cover W₀ ph X₀ u j tile → R12.Charged μ (1/8) u (fun fl v =>
        miss rk c w W₀ d τ tile fl (cand ph X₀ u v)) (purse c.P.σ j)

theorem Plan.actual (h : Plan c w X₀ n d ξ η A L M ε τ u)
    (s : c.P.σ < 1) (f : Fidelity rk c w μ X₀ n d τ u) (ph : Phase) :
    R12.Charged μ (1/8) u (fun fl v =>
      masked rk c w ξ η A ε n (w.h fl) (cand ph X₀ u v)) (1/1024) := by
  have z (j : ℕ) (hj : j ∈ Finset.range n) (tile) (ht : tile ∈ tilesAt j) :
      R12.Charged μ (1/8) u (fun fl v =>
        bound rk c w ξ η A ε j tile (w.h fl) (cand ph X₀ u v)) (2 * purse c.P.σ j) := by
    have i := Finset.mem_range.mp hj
    obtain ⟨W,k⟩ := cover (h.level i.le) ht ph X₀
    exact h.combine k i.le s (f ph j i tile ht W k)
  have r := R12.Charged.sum _ fun j hj => R12.Charged.sum _ (z j hj)
  refine charged_mono (r.cost ?_) fun fl v =>
    mask_bound rk c w ξ η A ε _ _ _ h.stage.base
  simp only [←Finset.mul_sum]
  linarith only [purse_sum s n]

#print axioms Plan.actual
end FH.S22
