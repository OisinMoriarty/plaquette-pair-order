/-
FH.Sv17_Funds. The geometric tail fits in the test allowance with the same numerical price as the clock estimate. Applies to every choice of positive fixed C₀.
-/
import FH.Sv17_Weighted
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}
variable {X : Fixd} {H : ℝ≥0∞}

def Enough (P : Params) (D : ℝ) : Prop :=
  Real.exp 1 ≤ D^P.σ ∧ ∀ u, D/ratio P ≤ u → u ≤ D →
    24 * D^P.σ ≤ P.C₀*u^(2*P.σ) ∧ 3 * u^(P.ζ+11*P.σ) ≤ u

theorem eventually_enough (hX : FixOk X) :
    ∀ᶠ D : ℝ in atTop, ∀ P, SameP X.P₀ P → Enough P D := by
  let k := ratio X.P₀
  have hk : 0 < k := ratio_pos hX
  have hs := hX.g11.1
  have pos := hX.pos.2.1
  have big := (tendsto_rpow_atTop hs).eventually (eventually_ge_atTop (Real.exp 1))
  have a := small_pow (by linarith : X.P₀.σ < 2*X.P₀.σ) 24
    (show 0 < X.P₀.C₀/k^(2*X.P₀.σ) by positivity)
  have b := small_pow (by linarith [hX.g11.2.2.1] : X.P₀.ζ + 11*X.P₀.σ < 1) 3
    (show 0 < 1/k by positivity)
  filter_upwards [big,a,b,eventually_gt_atTop 0] with D cut full size hd P s
  have ak : ratio P = k := ratio_same s
  unfold Enough
  rw [ak,s.2.2.1,s.2.2.2.1,s.2.2.2.2.2.2.2.1]
  refine ⟨cut,fun u hu hi => ⟨full.trans ?_,?_⟩⟩
  · rw [show X.P₀.C₀/k^(2*X.P₀.σ) * D^(2*X.P₀.σ) = X.P₀.C₀*(D/k)^(2*X.P₀.σ) by
      rw [Real.div_rpow hd.le hk.le];ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu (by positivity)) pos.le
  have hu0 : 0 < u := (div_pos hd hk).trans_le hu
  rw [Real.rpow_one,one_div,inv_mul_eq_div] at size
  have p : 0 ≤ X.P₀.ζ+11*X.P₀.σ := by linarith [hX.g11.2.2.2.1]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hi p)
    (by norm_num : (0:ℝ) ≤ 3)).trans (size.trans hu)

theorem enough_le (hX : FixOk X) (same : SameP X.P₀ P) (hd : 0 < D)
    (lo : D/ratio P ≤ u) (hi : u ≤ D) (hu : 0 < u) (a : Enough P D) :
    2*(3*u^P.ζ)*(Qt17.lower P H D u/2) ≤ u^(-10*P.σ)*TT P H u := by
  have k : 0 < ratio P := by rw [ratio_same same];exact ratio_pos hX
  have t : 0 ≤ P.θ₁ := by rw [same.2.2.2.2.1];exact (θ_pos hX).le
  have g : 0 ≤ P.γ := by rw [same.2.1];linarith [hX.g12.2.2,θ_pos hX]
  have p := Tu_ge g t k hd lo hi H
  have j : 3*u^P.ζ*u^P.σ/u ≤ u^(-10*P.σ) := by
    rw [div_le_iff₀ hu]
    have v := mul_le_mul_of_nonneg_left (a.2 u lo hi).2
      (Real.rpow_pos_of_pos hu (-10*P.σ)).le
    refine le_trans (le_of_eq ?_) v
    rw [mul_left_comm (u^(-10*P.σ)),← Real.rpow_add hu,mul_assoc,← Real.rpow_add hu]
    ring_nf
  have m := Qt17.tt_pos P H hd
  exact le_trans (le_of_eq (show 2*(3*u^P.ζ)*(Qt17.lower P H D u/2) =
    (3*u^P.ζ*u^P.σ/u)*(TT P H D/(ratio P)^3) by unfold Qt17.lower;ring))
    (mul_le_mul j p (by positivity) (by positivity))

#print axioms eventually_enough
#print axioms enough_le
end FH.Sv17
