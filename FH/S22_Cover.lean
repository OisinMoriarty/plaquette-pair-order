import FH.S22_Env
import FH.AE_All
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

structure Plan (c : Case) (w : Wit) (X₀ : V3) (n d : ℕ)
    (ξ η A L M ε τ u : ℝ) : Prop where
  stage : Stage c u ξ M d
  depth : w.Q.deep X₀ (ξ*c.D)
  terms : Terms c u L η A
  ε0 : 0 ≤ ε
  τ0 : 0 < τ
  tiny : Tiny c.P.σ L n τ
  fine : Fine c.P.σ L n M ε
  width : 256 ≤ u/2^n

structure Cover (W : R12.Panel) (ph : Phase) (X₀ : V3) (u : ℝ) (j : ℕ)
    (tile : Tile) : Prop where
  fits : ∀ v, R12.Fits W (cand ph X₀ u v) tile
  sized : W.Sized (u/2^j)
  a : 0 < W.along
  b : 0 < W.tall
  left : (W.along:ℝ) ≤ 2*(u/2^j)
  right : (W.tall:ℝ) ≤ 2*(u/2^j)
  down : 0 ≤ W.dt
  up : W.dt ≤ 2*(u/2^j)

theorem cover (h : 256 ≤ u/2^j) (e : tile ∈ tilesAt j) (ph : Phase) (X₀ : V3) :
    ∃ W, Cover W ph X₀ u j tile := by
  obtain ⟨W,a,b,c,p,q,r,s,t⟩ := R12.patch_embedding ph X₀ u j tile h e
  exact ⟨W,a,b,c,p,q,r,s,t⟩

theorem Plan.level (h : Plan c w X₀ n d ξ η A L M ε τ u) (i : j ≤ n) : 256 ≤ u/2^j :=
  h.width.trans (div_le_div_of_nonneg_left h.stage.base.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) i))

#print axioms cover
end FH.S22
