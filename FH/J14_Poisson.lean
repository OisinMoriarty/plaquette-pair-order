/- Exponential activity bound for the open kernel with any wall. -/
import FH.J12_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J14
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.B FH.BR

def factor (P : Params) := Real.exp 1 * (1056*P.τ)
def tilt (ℓ : List Ev) := er (Real.exp ℓ.length)

lemma poisson (P : Params) (hb : n3 b ≤ 1) (Q : Box) :
    EPi P b Q (fun fl => tilt (lst fl.2.1 fl.2.2)) ≤ er (Real.exp (factor P * Q.vol)) := by
  have τ := P.hτ
  have hl := Q.hlen
  have hs : Summable fun ev => okRate P b Q ev :=
    summable_of_ne_finset_zero (s:=evs Q.sites) fun ev h => by
      unfold okRate; rw [if_neg fun h' => h (ok_mem h')]
  have nn := okRate_nonneg P b Q
  have hT : (∑' ev, er (okRate P b Q ev)) = er (totRate P b Q) :=
    (ENNReal.ofReal_tsum_of_nonneg nn hs).symm
  have ht : 0 ≤ totRate P b Q := tsum_nonneg nn
  let y := Real.exp 1 * totRate P b Q * Q.len
  have y0 : 0 ≤ y := by unfold y;positivity
  have term (n : ℕ) :
      (∑' ev : Fin n → FreeEvent, er (∏ i, okRate P b Q (ev i)) *
        ∫⁻ ts in simplex Q n, tilt (lst ts ev)) ≤ er (y^n/n.factorial) := by
    have E (ev : Fin n → FreeEvent) : er (∏ i, okRate P b Q (ev i)) =
        ∏ i, er (okRate P b Q (ev i)) := ENNReal.ofReal_prod_of_nonneg fun i _ => nn _
    have t (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
        tilt (lst ts ev) = er (Real.exp n) := by simp [tilt,lst]
    simp_rw [t,E,setLIntegral_const]
    rw [ENNReal.tsum_mul_right,tsum_fin_prod (fun e => er (okRate P b Q e)) n,hT]
    refine le_trans (mul_le_mul_left' (mul_le_mul_left' (simplex_vol Q n) _) _) (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow ht,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul,mul_one]]
    unfold y
    rw [mul_pow,mul_pow];ring
  unfold EPi
  refine le_trans (mul_le_mul_left' (ENNReal.tsum_le_tsum term) _) ?_
  have series : (∑' n : ℕ, y^n / n.factorial) = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  unfold FH.B.er
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial y),
      series,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    ((add_le_of_nonpos_left (by nlinarith : -(totRate P b Q * Q.len) ≤ 0)).trans ?_))
  have t := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (totRate_le P hb Q) (Real.exp_pos 1).le) hl.le
  unfold y factor Box.vol
  linarith only [t]

end FH.J14
#print axioms FH.J14.poisson
