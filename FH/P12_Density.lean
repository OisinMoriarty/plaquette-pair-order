/- The shift density at any single lattice point is uniform in phase and candidate. -/
import FH.P12_Shift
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

def spread (J κ₀ : ℝ) := (256*J/κ₀)^3

theorem spread_pos (hJ : 0 < J) (hκ : 0 < κ₀) : 0 < spread J κ₀ := by
  unfold spread;positivity

theorem density_ratio (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u₀) :
    (volume (cubeS κ u₀))⁻¹ * er 512^3 ≤ er (spread J κ₀ / D^3) := by
  have hp := hκ.trans_le hk
  have hq : 0 < u₀ := pos_of_mul_pos_right (hd.trans_le hu) hJ.le
  have h₁ : 512/(2*κ*u₀) ≤ 256*J/κ₀/D := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hg := (mul_le_mul_of_nonneg_left hu hκ.le).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
    linarith only [hg]
  rw [cube_vol,←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_pow (by norm_num),
    ←ENNReal.ofReal_inv_of_pos (by positivity),←ENNReal.ofReal_mul (by positivity),spread,
    ←div_pow,inv_mul_eq_div,←div_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h₁ _)

theorem single (hJ : 0 < J) (hκ : 0 < κ₀) (hk : κ₀ ≤ κ)
    (hd : 0 < D) (hu : D ≤ J*u₀) (W : Panel) (x : V3) (p : Pos) (a : ℝ) :
    Env κ u₀ ((capture W x u₀ p).indicator fun _ => er a)
      (er (spread J κ₀ / D^3 * a)) := by
  have hm := capture_ms W x u₀ p
  refine ⟨_,measurable_const.indicator hm,?_,Eventually.of_forall fun _ => le_rfl⟩
  unfold placeE
  rw [lintegral_indicator_const hm,ENNReal.ofReal_mul (div_nonneg (spread_pos hJ hκ).le (by positivity))]
  refine (mul_le_mul_left' (mul_le_mul_left' (Measure.restrict_le_self _) _) _).trans ?_
  rw [capture_vol,mul_comm (er a),←mul_assoc]
  exact mul_le_mul_right' (density_ratio hJ hκ hk hd hu) _

#print axioms density_ratio
#print axioms single
end FH.QG.SH.MF.Tr.R12
