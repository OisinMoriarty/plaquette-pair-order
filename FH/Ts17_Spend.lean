/-
FH.Ts17_Spend. Two good trace averages and a small incidence count leave half of the allowance for the mobile-word test.
-/
import FH.Ts17_Gain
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

theorem Rates.sparse (r : Rates P D L) (hx : FixOk X) (same : SameP X.P₀ P)
    (lo : D/ratio P ≤ u) (hi : u ≤ D) {v : ℝ}
    (s : v ≤ Qt17.lower P H₀ D u / 2) :
    2 * u^P.ζ * v ≤ TT P H₀ u / L^18 := by
  have y := r.lt
  have d := r.d
  have k := r.k
  have q := r.pay hx same lo hi H₀
  have ht := Qt17.tt_pos P H₀ d
  have hu : 0 < u := (div_pos d k).trans_le lo
  have w : u^P.σ ≤ L := (Real.rpow_le_rpow hu.le hi r.hs.le).trans_eq r.eq.symm
  have f := r.short lo hi
  refine (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*u^P.ζ)).trans ?_
  unfold Qt17.lower
  calc
    _ ≤ 2*((L^20)⁻¹*((L^20)⁻¹*u)) * (L * TT P H₀ u/u/2) := by gcongr
    _ = TT P H₀ u / L^39 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (Qt17.tt_pos _ _ hu).le (by positivity)
      (pow_le_pow_right₀ r.one (by decide))

theorem Rates.extra (r : Rates P D L) {a y : ℝ} (hy : 0 < y) (hs : R.s ≤ D)
    (hn : 0 < R.s) (hr : (P.B:ℝ) ≤ R.s) (hb : 0 ≤ a)
    (hw : D^2*L^47 ≤ y) (depth : (2:ℝ)^m ≤ L^2)
    (price : a ≤ (2/tol P + 1)*(y/L^18)) :
    mult P R * (6*R.s^2*P.B*2^m + 4/P.h₀*4^m*a) ≤ (R.s^(-10*P.σ) * y)/2 := by
  have p := r.lt
  have t := r.hp
  have q := tol_pos t
  have d := r.d
  have dep : (4:ℝ)^m ≤ L^4 := by
    rw [show (4:ℝ)^m=((2:ℝ)^m)^2 by rw [← pow_mul,mul_comm,pow_mul];norm_num,
      show L^4=(L^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) depth 2
  have x : R.s^2 * L^2 ≤ y / L^14 := by
    rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact (mul_le_mul (pow_le_pow_left₀ hn.le hs 2)
      (pow_le_pow_right₀ r.one (by decide : 2+14 ≤ 47)) (by positivity) (by positivity)).trans hw
  have left : 6*R.s^2*P.B*2^m ≤ 6*P.B*(y/L^14) := by
    rw [show 6*R.s^2*P.B*2^m = 6*P.B*(R.s^2*2^m) by ring]
    gcongr
    exact (mul_le_mul_of_nonneg_left depth (sq_nonneg _)).trans x
  have right : 4/P.h₀*4^m*a ≤ (4/P.h₀*(2/tol P + 1))*(y/L^14) := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left dep (by positivity : 0 ≤ 4/P.h₀)) price hb
      (by positivity)).trans_eq ?_
    field_simp
  refine (mul_le_mul (r.count hr hs) (add_le_add left right) (by positivity) p.le).trans ?_
  rw [← add_mul]
  have c : 2 * factor P ≤ L^3 := r.fee.trans (le_self_pow₀ r.one (by decide))
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (r.security hn hs) hy.le) (by norm_num))
  change L*(factor P*(y/L^14)) ≤ (1/L^10*y)/2
  field_simp
  linarith only [c]

#print axioms Rates.sparse
#print axioms Rates.extra
end FH.Ts17
