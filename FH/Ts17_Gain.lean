/-
FH.Ts17_Gain. Choose the generation depth before the placement, with enough room even for the shortest side and the smallest amplitude.
-/
import FH.Ts17_Capacity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}

theorem Rates.pay (r : Rates P D L) (hx : FixOk X) (same : SameP X.P₀ P)
    (lo : D/ratio P ≤ u) (hi : u ≤ D) (H : ℝ≥0∞) :
    TT P H D / (ratio P)^3 ≤ TT P H u := by
  have t : 0 ≤ P.θ₁ := by rw [same.2.2.2.2.1];exact (θ_pos hx).le
  have g : 0 ≤ P.γ := by rw [same.2.1];linarith [hx.g12.2.2,θ_pos hx]
  exact Tu_ge g t r.k r.d lo hi H

theorem Rates.den_u (r : Rates P D L) (hx : FixOk X) (same : SameP X.P₀ P)
    (lo : D/ratio P ≤ u) (hi : u ≤ D) (H : ℝ≥0∞) :
    D^2 * L^47 ≤ TT P H u := by
  have p := r.lt
  have k := r.k
  refine le_trans ?_ (r.pay hx same lo hi H)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (r.den H)
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ k.le r.up 3)
    (show 0 ≤ D^2*L^47 by positivity)
  exact a.trans_eq (by ring)

theorem Rates.choose (r : Rates P D L) :
    ∃ m : ℕ, (2:ℝ)^m ≤ L^2 ∧ 48*L/2^m ≤ P.h₀/4 := by
  let m := lastLevel 1 (L^2)
  have p := r.lt
  have y := r.hp
  have b := FH.Fin.lastLevel_spec 1 (L^2) one_pos (by rw [Nat.cast_one]; exact one_le_pow₀ r.one)
  rw [Nat.cast_one] at b
  refine ⟨m,?_,?_⟩
  · have t : 1 ≤ L^2 / 2^m := b.1
    rwa [one_le_div (by positivity)] at t
  have u : L^2 < 2*2^m := by
    have v : L^2 / 2^m < 2*1 := b.2
    rwa [mul_one,div_lt_iff₀ (by positivity)] at v
  have a := mul_le_mul_of_nonneg_right ((div_le_iff₀ y).mp r.half) p.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [a,mul_le_mul_of_nonneg_left u.le y.le]

theorem Rates.security (r : Rates P D L) (hu : 0 < u) (hi : u ≤ D) :
    1/L^10 ≤ u^(-10*P.σ) := by
  rw [r.eq,← Real.rpow_mul_natCast r.d.le,one_div,← Real.rpow_neg r.d.le]
  push_cast
  rw [show -(P.σ * 10) = -10 * P.σ by ring]
  exact Real.rpow_le_rpow_of_nonpos hu hi (by linarith [r.hs])

#print axioms Rates.choose
#print axioms Rates.den_u
#print axioms Rates.security
end FH.Ts17
