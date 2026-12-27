import FH.S22_Fund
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

structure Terms (c : Case) (u L η A : ℝ) : Prop where
  parent : 0 < c.D
  amp : c.a = primary c
  gamma : 0 ≤ c.P.γ
  pos : 0 < u
  le : u ≤ c.D
  low : c.D/u ≤ L
  high : u/c.D ≤ 2/c.P.K
  cost : 0 ≤ A
  enough : Fund c.P.γ c.P.σ η A c.P.K

theorem Terms.funded (h : Terms c u L η A) (ht : 0 < t) :
    fee c u t * core A η t (u/c.D) ≤ rate c.P.σ t * reserve c.P.σ := by
  have a := div_pos h.pos h.parent
  refine (mul_le_mul_of_nonneg_right (fee_bound h.parent h.pos ht h.amp)
    (core_pos h.cost a ht η)).trans ?_
  rw [yield_eq _ a]
  exact mul_le_mul_of_nonneg_left (h.enough _ a h.high) (rate_pos _ ht).le

theorem Terms.fee_le (h : Terms c u L η A) (ht : 0 < t) :
    fee c u t ≤ rate c.P.σ t * (t^4*L^4) := by
  have a := div_pos h.pos h.parent
  have b : u / c.D ≤ 1 := (div_le_one h.parent).mpr h.le
  have y : (u/c.D)⁻¹ ≤ L := by rw [inv_div];exact h.low
  have z := Real.rpow_le_one a.le b h.gamma
  refine (fee_bound h.parent h.pos ht h.amp).trans ?_
  refine le_trans (b:=t^c.P.σ*t*1^2*L^4) ?_ (le_of_eq ?_)
  · gcongr
  unfold rate
  field_simp

#print axioms Terms.funded
#print axioms Terms.fee_le
end FH.S22
