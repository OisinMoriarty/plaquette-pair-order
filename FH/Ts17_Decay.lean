/-
FH.Ts17_Decay. Both scaled trace expectations have a common vanishing bound. The witness estimate is used with the larger of the two available A values.
-/
import FH.Ts17_Factor
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {n : ℕ}
variable {L u : ℝ} {X : Fixd} {H₀ : ℝ≥0∞}
variable {A g C t : ℝ}

theorem Rates.high (r : Rates P D L) :
    L^18 * ((L^20)⁻¹ : ℝ)^(1-P.σ) ≤ 1 / L := by
  have p := r.lt
  have b : 19 ≤ (20:ℝ)*(1-P.σ) := by linarith [r.z,r.small]
  have g : L^19 ≤ (L^20)^(1-P.σ) := by
    rw [← Real.rpow_natCast L 19,← Real.rpow_natCast L 20,← Real.rpow_mul p.le]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le r.one b
  rw [Real.inv_rpow (by positivity),← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) g).trans_eq (by field_simp)

theorem Rates.surface (r : Rates P D L) (H : ℝ≥0∞) :
    D^(2+2*P.σ) / TT P H D ≤ 1/L^48 := by
  have a := r.lt
  have p := r.d
  have h := Qt17.tt_pos P H p
  rw [div_le_div_iff₀ h (by positivity),one_mul]
  refine le_trans (le_of_eq ?_) (r.den H)
  rw [Real.rpow_add p,Real.rpow_two,show D^(2*P.σ)=L^2 by rw [r.eq,mul_comm,
    Real.rpow_mul p.le,Real.rpow_two]]
  ring

theorem Rates.price (r : Rates c.P c.D L) (hx : FixOk X)
    (ha : w.A c g ≤ A*c.T) (m : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (y : m*t^(1-c.P.σ) ≤ 1/L) (p : m ≤ L^18) :
    m * (C * (t^(1-c.P.σ) * Ahat X c w g / c.T + c.D^(2+2*c.P.σ) / c.T)) ≤
      C*(|A|+2)/L := by
  have d : 0 < c.T := Qt17.tt_pos _ _ r.d
  have hl := r.lt
  have e := mul_le_of_le_one_left d.le (Real.rpow_le_one_of_one_le_of_nonpos r.big.le
    (by linarith [hx.g8.1] : -X.κd / 2 ≤ 0))
  have b : Ahat X c w g/c.T ≤ |A|+1 := by
    rw [div_le_iff₀ d]
    unfold Ahat
    linarith only [ha,e,mul_le_mul_of_nonneg_right (le_abs_self A) d.le]
  have q : m*(c.D^(2+2*c.P.σ)/c.T) ≤ 1/L := by
    have a := mul_le_mul p (r.surface c.H)
      (by have := r.d;change 0 ≤ c.D^(2+2*c.P.σ)/c.T;positivity) (by positivity)
    refine a.trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hl,one_mul,← pow_succ]
    exact pow_le_pow_right₀ r.one (by decide)
  have a := mul_le_mul_of_nonneg_left b (show 0 ≤ m*t^(1-c.P.σ) by positivity)
  have z := (a.trans (mul_le_mul_of_nonneg_right y (by positivity))).trans le_rfl
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (add_le_add z q) hc).trans_eq ?_) <;> ring

#print axioms Rates.price
end FH.Ts17
