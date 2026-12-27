/-
FH.Qt17_Uniform. Uniform gain in the test-4 allowance. The exponent required is only 2δ < σ.
-/
import FH.Qt17_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {X : Fixd} {H : ℝ≥0∞} {C e z : ℝ}

def scale (P : Params) (H : ℝ≥0∞) (D : ℝ) := D^(2*P.δ) * TT P H D

theorem scale_pos (P : Params) (H : ℝ≥0∞) (hD : 0 < D) : 0 < scale P H D :=
  mul_pos (Real.rpow_pos_of_pos hD _) (tt_pos P H hD)

theorem threshold (hD : 0 < D) (hu : 0 < u) (hk : 0 < ratio P)
    (bound : z ≤ C*scale P H D)
    (pay : 2*24576*C*(ratio P)^3 * D^(2*P.δ) ≤ e*u^P.σ) :
    z*(24576/u)/(lower P H D u/2) ≤ e := by
  have ht := tt_pos P H hD
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound (by positivity))
    (half_pos (lower_pos (H:=H) hD hu hk)).le) ?_
  unfold scale lower
  field_simp
  linarith only [pay]

theorem sized (hX : FixOk X) (C : ℝ) (he : 0 < e) :
    ∀ᶠ D : ℝ in atTop, ∀ P, SameP X.P₀ P → ∀ u, D/ratio P ≤ u →
    2*24576*C*(ratio P)^3 * D^(2*P.δ) ≤ e*u^P.σ := by
  let k := ratio X.P₀
  have hk : 0 < k := ratio_pos hX
  have hs := hX.g11.1
  have lt : 2*X.P₀.δ < X.P₀.σ := by unfold Params.δ;linarith
  have p := small_pow lt (2*24576*C*k^3) (show 0 < e/k^X.P₀.σ by positivity)
  filter_upwards [p,eventually_gt_atTop 0] with D b hd P s u hu
  have ak : ratio P = k := ratio_same s
  have ad : P.δ = X.P₀.δ := by unfold Params.δ;rw [s.2.2.1]
  rw [ak] at hu
  rw [ak,ad,s.2.2.1]
  refine b.trans ?_
  rw [show e/k^X.P₀.σ * D^X.P₀.σ = e*(D/k)^X.P₀.σ by
    rw [Real.div_rpow hd.le hk.le];ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hs.le) he.le

#print axioms threshold
#print axioms sized
end FH.Qt17
