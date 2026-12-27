import FH.S22_Algebra
import FH.S22_Occupy
import FH.P12_Distribute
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

structure Stage (c : Case) (u ξ M : ℝ) (d : ℕ) : Prop where
  D : 512 ≤ c.D
  large : 256 ≤ u
  pos : 0 < d
  lo : c.D/d ≤ M
  hi : (d:ℝ) ≤ u
  short : 12*(u/c.D) ≤ ξ/4

theorem Stage.top (h : Stage c u ξ M d) : 0 < c.D := by linarith [h.D]
theorem Stage.base (h : Stage c u ξ M d) : 0 < u := by linarith [h.large]
theorem Stage.center (h : Stage c u ξ M d) : 6*u ≤ ξ*c.D := by
  have e := h.short
  rw [←mul_div_assoc,div_le_iff₀ h.top] at e
  linarith [h.large]
theorem Stage.margin (h : Stage c u ξ M d) : 0 < ξ :=
  by linarith [h.short,div_pos h.base h.top]

theorem Stage.card_cost (h : Stage c u ξ M d)
    (hQ : Q.IsCube) (eQ : Q.s = c.D) (hb : 0 < b) (o : Fin 3) (X₀ : V3) (a : ℕ) :
    ((near Q o X₀ u h.pos a hb).card:ℝ) / c.D^3 ≤ 4096 := by
  rw [div_le_iff₀ (pow_pos h.top _)]
  exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
    (R12.anchors_card hQ eQ h.D o d a b)

def dens := R12.spread 1 (1/8)
theorem dens_pos : 0 < dens := R12.spread_pos (by norm_num) (by norm_num)

def price (z t A η M ε : ℝ) := dens * z⁻¹^3 *
  (128*t⁻¹^4*z^4*(A*z^(2+η)) + 4096*M^2*ε)

#print axioms Stage.card_cost
end FH.S22
