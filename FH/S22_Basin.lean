import FH.S22_Charge
import FH.FR_Cite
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

theorem Stage.width (h : Stage c u ξ M d) : 48*u ≤ ξ*c.D := by
  have e := h.short
  rw [←mul_div_assoc,div_le_iff₀ h.top] at e
  linarith

theorem Stage.room (h : Stage c u ξ M d) (e : Q.deep X₀ (ξ*c.D))
    (hv : v₀ ∈ cubeS (1/8) u) : R12.Room Q (cand ph X₀ u v₀) (ξ/2*c.D) := by
  intro y hy
  have r := h.width
  have t := h.large
  rw [Box.deep,show ξ/2*c.D = 1/16*(8*(ξ*c.D)) by ring]
  exact cand_deep (by linarith) h.base (by linarith) (by rw [mul_div_cancel_left₀ _ (by norm_num)];exact e) hv hy

theorem Stage.active (h : Stage c u ξ M d) (e : Q.deep X₀ (ξ*c.D))
    (hf : R12.Fits W₀ (cand ph X₀ u v₀) tile) (hv : v₀ ∈ cubeS (1/8) u)
    (hb : 0 < W₀.tall) (ht : 1 ≤ t)
    (wa : (W₀.along:ℝ) ≤ 2*(u/t)) (wb : (W₀.tall:ℝ) ≤ 2*(u/t)) :
    W₀.index (cand ph X₀ u v₀) ∈ near Q W₀.dir X₀ u h.pos W₀.along hb := by
  have a := mul_le_mul_of_nonneg_left (div_le_self h.base.le ht) (by norm_num : (0:ℝ) ≤ 2)
  exact occupy hf h.large hv h.pos hb h.hi (wa.trans a) (wb.trans a) (h.room e hv)
    (by linarith [h.large,h.hi,h.width])

#print axioms Stage.active
end FH.S22
