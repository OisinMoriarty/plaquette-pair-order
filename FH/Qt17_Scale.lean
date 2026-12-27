/-
FH.Qt17_Scale. A common test-4 threshold for both screened and regular candidates. The lower bound on the side also compares the fine clock resolutions.
-/
import FH.Qt17_Slot
import FH.FR_Cite2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}
variable {X : Fixd} {H : ℝ≥0∞}

def lower (P : Params) (H : ℝ≥0∞) (D u : ℝ) :=
  u^P.σ * (TT P H D/(ratio P)^3) / u

theorem tt_pos (P : Params) (H : ℝ≥0∞) (hD : 0 < D) : 0 < TT P H D :=
  mul_pos (sq_pos_of_pos (amp_pos _ _ hD)) (by positivity)

theorem lower_pos (hD : 0 < D) (hu : 0 < u) (hk : 0 < ratio P) :
    0 < lower P H D u := by
  have := tt_pos P H hD
  unfold lower;positivity

theorem lower_le (hX : FixOk X) (same : SameP X.P₀ P) (hD : 0 < D)
    (lo : D/ratio P ≤ u) (hi : u ≤ D) (hu : 1 ≤ u) :
    lower P H D u ≤ if Screened P H u then u^(2+P.σ) else u^P.σ * TT P H u / u := by
  have up : 0 < u := by linarith
  have k : 0 < ratio P := by rw [ratio_same same];exact ratio_pos hX
  have t : 0 ≤ P.θ₁ := by rw [same.2.2.2.2.1];exact (θ_pos hX).le
  have g : 0 ≤ P.γ := by rw [same.2.1];linarith [hX.g12.2.2,θ_pos hX]
  have a := Tu_ge g t k hD lo hi H
  have b : lower P H D u ≤ u^P.σ * TT P H u / u := by unfold lower;gcongr
  split
  · have h : TT P H u ≤ u^3 := by
      unfold TT
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (amp_pos P H up).le (amp_le_one hX same H hu))
    refine b.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) up.le).trans_eq ?_)
    rw [Real.rpow_add up,Real.rpow_two]
    field_simp
  exact b

theorem compare_q (hD : 0 < D) (hk : 0 < ratio P) (hs : 0 ≤ P.σ) (lo : D/ratio P ≤ u) :
    qAp P u ≤ qp P D := by
  have h := Real.rpow_le_rpow (by positivity) lo (by positivity : 0 ≤ 4*P.σ)
  unfold qAp qp
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine le_trans (le_of_eq ?_) h
  rw [Real.div_rpow hD.le hk.le]
  unfold ratio
  rw [show -4*P.σ= -(4*P.σ) by ring,Real.rpow_neg (by positivity)]
  ring

#print axioms lower_le
#print axioms compare_q
end FH.Qt17
