import FH.S22_Levy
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

def miss (rk : RankRule) (c : Case) (w : Wit) (W₀ : R12.Panel) (d : ℕ)
    (τ : ℝ) (tile : Tile) (fl : FreeList) (V : Box) : ℝ≥0∞ :=
  if |Fc rk c.P (w.h fl) V tile| ≤ |center c w fl W₀ d V| + τ*unit c then 0 else 1

def extra (c : Case) (w : Wit) (W₀ : R12.Panel) (j d : ℕ)
    (ξ η A ε τ : ℝ) (fl : FreeList) (V : Box) : ℝ≥0∞ :=
  if Guard c w ξ η A ε fl then er (cap c V.s τ j (center c w fl W₀ d V)) else 0

theorem bound_le (h : 0 < c.D) (s : 0 < Q.s) (rk : RankRule) (w : Wit) (fl : FreeList)
    (ξ η A ε τ : ℝ) (j d : ℕ) (W₀ : R12.Panel) (tile : Tile) :
    bound rk c w ξ η A ε j tile (w.h fl) Q ≤
      extra c w W₀ j d ξ η A ε τ fl Q + miss rk c w W₀ d τ tile fl Q := by
  change (if Guard c w ξ η A ε fl then clip rk c (w.h fl) Q j tile else (0:ℝ≥0∞)) ≤ _
  unfold extra miss
  split
  swap
  · exact zero_le _
  split
  · rename_i r
    rw [add_zero]
    exact (min_le_right _ _).trans (cap_bound h s j r)
  exact (min_le_left _ _).trans le_add_self

#print axioms bound_le
end FH.S22
