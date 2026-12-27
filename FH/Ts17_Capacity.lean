/-
FH.Ts17_Capacity. The test allowance absorbs the number of levels and surface term. The weighted height gains two factors at the chosen trace cutoff.
-/
import FH.Ts17_Rates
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

theorem Rates.lt (r : Rates P D L) : 0 < L := lt_of_lt_of_le zero_lt_one r.one

theorem Rates.d (r : Rates P D L) : 0 < D := lt_trans zero_lt_one r.big

theorem Rates.count (r : Rates P D L) (lo : (P.B:ℝ) ≤ R.s) (hi : R.s ≤ D) :
    mult P R ≤ L := by
  have h : 0 < P.B := by exact_mod_cast (by linarith [r.gr] : (0:ℝ) < P.B)
  unfold mult
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans (add_le_add ?_ le_rfl) r.log
  rw [le_div_iff₀ (Real.log_pos one_lt_two),← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact (two_pow_lastLevel_le h lo).trans
    ((div_le_self (by linarith [r.gr]) (by linarith [r.gr])).trans hi)

theorem Rates.short (r : Rates P D L) (lo : D/ratio P ≤ u) (hi : u ≤ D) :
    u^P.ζ ≤ (L^20)⁻¹ * ((L^20)⁻¹ * u) := by
  have a := r.lt
  have d := r.d
  have k := r.k
  have hu : 0 < u := (div_pos d k).trans_le lo
  have e : D^P.ζ * L^41 ≤ D := by
    rw [r.eq,← Real.rpow_mul_natCast d.le,← Real.rpow_add d]
    push_cast
    exact (Real.rpow_le_rpow_of_exponent_le r.big.le (by linarith [r.small] :
      P.ζ+P.σ*41 ≤ 1)).trans_eq (Real.rpow_one D)
  refine (Real.rpow_le_rpow hu.le hi r.z.le).trans ?_
  have g := (e.trans ((div_le_iff₀ k).mp lo)).trans (mul_le_mul_of_nonneg_left r.up hu.le)
  field_simp
  apply le_of_mul_le_mul_right _ a
  exact le_trans (le_of_eq (by ring)) g

theorem Rates.den (r : Rates P D L) (H : ℝ≥0∞) :
    D^2 * L^50 ≤ TT P H D := by
  have d := r.d
  have t : D^(-P.γ) ≤ amp P H D := le_max_left ..
  unfold TT
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) t 2) (by positivity))
  rw [r.eq,← Real.rpow_mul_natCast d.le,← Real.rpow_mul_natCast d.le,← Real.rpow_natCast D 2,
    ← Real.rpow_natCast D 3,← Real.rpow_add d,← Real.rpow_add d]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le r.big.le (by linarith [r.room])

#print axioms Rates.short
#print axioms Rates.den
end FH.Ts17
