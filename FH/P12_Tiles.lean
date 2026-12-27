/- The actual cardinal factor is six times the square of the dyadic level denominator. -/
import FH.P12_Allowance
import FH.P12_Distribute
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}
variable {c : Case} {w : Wit} {R : Patch} {Y₀ : Fixd} {rk₀ : FH.B.RankRule}
variable {J K ε σ ξ : ℝ}
open Gauge
variable {ph : Phase} {X₀ v₀ : V3} {d₀ u₀ κ κ₀ ξ₀ : ℝ} {ρ : RCand} {j : ℕ}
open Classical
variable {ι : Type} {f₀ g₀ : V3 → ℝ≥0∞} {c₁ c₂ : ℝ≥0∞}
variable {F₀ G₀ : FreeList → V3 → ℝ≥0∞}

theorem tile_count (j : ℕ) (A : ℝ) :
    ∑ _ ∈ tilesAt j, A = 6*((2:ℝ)^j)^2*A := by
  rw [FH.Fin.sum_tilesAt]
  simp [Finset.card_product,show Fintype.card Face = 6 by decide]
  ring

def listPrice (D σ A r δ c : ℝ) := δ / D^3 * (r^3*(c * allot D σ A r))

theorem level_bill (hd : 0 < D) (hr : 0 < r) (hl : r*(2:ℝ)^j ≤ D) (ha : 0 ≤ A)
    (hs : 0 ≤ s) (hc : 0 ≤ C) (σ : ℝ) :
    ∑ _ ∈ tilesAt j, listPrice D σ A r s C ≤ (6*s*C)*(r/D*A + D^2*r^σ) := by
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ r*(2:ℝ)^j by positivity) hl 2)
    (show 0 ≤ 6*s*C*(r/D^3*A + r^σ) by positivity)
  calc
    _ = (6*s*C*(r/D^3*A + r^σ))*(r*(2:ℝ)^j)^2 := by
      rw [tile_count,listPrice,allot,Real.rpow_sub_one hr.ne']
      field_simp
    _ ≤ _ := hn.trans_eq (by field_simp)

def expense (rk : RankRule) (P : Params) (r : ℝ) (T : Tile) (h : MHist) (V : Box) :=
  r^3 * hfun (|FH.Fc rk P h V T|/r^2)

theorem expense_nn (hr : 0 < r) (rk : RankRule) (P : Params) (T : Tile) (h : MHist) (V : Box) :
    0 ≤ expense rk P r T h V :=
  mul_nonneg (by positivity) (le_min (sq_nonneg _) (abs_nonneg _))

#print axioms level_bill
end FH.QG.SH.MF.Tr.R12
