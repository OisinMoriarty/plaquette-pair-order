import FH.S22_Budget
import FH.D_Pins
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

theorem rates (σ : ℝ) (j : ℕ) :
    (4:ℝ)^j * rate σ (2^j) = ((2:ℝ)^(σ-1))^j := by
  rw [show (4:ℝ)^j = ((2:ℝ)^j)^2 by rw [←pow_mul,mul_comm,pow_mul];norm_num,
    Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0),div_pow]
  unfold rate
  rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) j σ,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) σ j,mul_comm σ]
  field_simp

theorem purse_pos (s : σ < 1) (j : ℕ) : 0 < purse σ j :=
  mul_pos (mul_pos (by norm_num) (rate_pos _ (by positivity))) (reserve_pos s)

theorem purse_sum (s : σ < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ _ ∈ tilesAt j, purse σ j) ≤ 1/2048 := by
  refine (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range n) => show
    ∑ _ ∈ tilesAt j, purse σ j ≤ 72 * ((2:ℝ)^(σ-1))^j * reserve σ from ?_)).trans ?_
  · rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (card_tilesAt j) (purse_pos s _).le).trans_eq ?_
    rw [←rates]
    unfold purse;ring
  rw [←Finset.sum_mul,←Finset.mul_sum]
  unfold reserve
  linarith only [geom_sum_mul ((2:ℝ)^(σ-1)) n,
    show 0 ≤ ((2:ℝ)^(σ-1))^n by positivity]

#print axioms purse_sum
end FH.S22
