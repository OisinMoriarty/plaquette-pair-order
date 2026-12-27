/-
Integration of the dyadic logarithmic gap charges. The polynomial prefactor depends only on the number of events and the time period.
-/
import FH.DT_LogGap
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Alter
open Classical
variable {m n H : ℕ} {q C : ℝ} {g : Times n → ℝ≥0∞}

theorem Stable.logPay (hg : Stable C m g) (hC : 0 ≤ C) (ha : Amp C H)
    (hm : 2 ≤ m) (hq : 0 < q) (q1 : q ≤ 1) :
    (∫⁻ ts, g ts * logPay m q ts) ≤ er (2 * q * coeff H m n) * ∫⁻ ts, g ts := by
  simp only [Alter.logPay,← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (fun k => (hg.ms.mul (pay_ms _ _)).aemeasurable)]
  refine (ENNReal.tsum_le_tsum (fun k => hg.pay hC ha hm (show 0 < q / 2^k by positivity)
    ((div_le_self hq.le (one_le_pow₀ (by norm_num))).trans q1))).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul_right' (le_of_eq ?_) _
  have e (k : ℕ) : er (q/2^k * coeff H m n) = (2:ℝ≥0∞)⁻¹ ^ k * er (q * coeff H m n) := by
    rw [show q/2^k * coeff H m n = (2:ℝ)⁻¹ ^ k * (q * coeff H m n) by rw [inv_pow]; ring,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  simp only [e,ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  rw [mul_assoc,ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num)]; norm_num

def gapC (H : ℕ) : ℝ := 18 * 2^(H*2)
theorem gapC_pos (H : ℕ) : 0 < gapC H := by unfold gapC; positivity
def deg (H : ℕ) := 2+H*2
def Poly (k : ℕ) (h : THist) := er (((h.2.length:ℝ)+1)^k)

theorem coeff_poly (H m n : ℕ) (q : ℝ) :
    ((n:ℝ)+1)*(2*q*coeff H m n) = gapC H * q * m * ((n:ℝ)+1)^deg H := by
  unfold deg gapC coeff seed
  rw [inv_pow,div_eq_mul_inv,inv_inv,← pow_mul,mul_pow,pow_add]
  ring

theorem qpr_le (P : Params) (m : ℕ) : qpr P m ≤ 1 := by
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem Stable.gap (hg : Stable C m g) (hC : 0 ≤ C) (ha : Amp C H)
    (hm : 2 ≤ m) (P : Params) (x : Word) (ev : Fin n → FreeEvent) :
    (∫⁻ ts, g ts * gapX P m (tH x ts ev)) ≤
      er (gapC H * qpr P m * m) * ∫⁻ ts, g ts * Poly (deg H) (tH x ts ev) := by
  refine le_trans (b := ∫⁻ ts, ((n:ℝ≥0∞)+1) * (g ts * Alter.logPay m (qpr P m) ts))
    (lintegral_mono fun ts => ?_) ?_
  · by_cases z : g ts = 0
    · rw [z,zero_mul]; exact zero_le _
    rw [mul_left_comm]
    exact mul_le_mul_left' (gap_all (hg.reg ts z).1 (hg.reg ts z).2 P x ev) _
  · have q0 : 0 < qpr P m := Real.exp_pos _
    have p0 := gapC_pos H
    rw [lintegral_const_mul' _ _ (by finiteness)]
    refine (mul_le_mul_left' (hg.logPay hC ha hm q0 (qpr_le P m)) _).trans ?_
    simp only [Poly,tH,List.length_ofFn]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),coeff_poly,ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by ring)

theorem gap_poly {ε : ℝ} {Φp : State → ℕ → FHG.MPot} {S : State}
    (pf : FHG.PotOkM ε (Φp S m)) (hd : b₀ ∣ m) (hm : 0 < m)
    (P : Params) (b : V3_D) (ha : Amp costTime H) :
    ZperF P (tor Φp S) m b (gapX P m) ≤ er (gapC H * qpr P m * m) * ZperF P (tor Φp S) m b (Poly (deg H)) := by
  have hm2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd hm hd)
  rw [zperF_eq,zperF_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  let f := wT P (tor Φp S) m b (w0 m x) ev
  have e (X : THist → ℝ≥0∞) :
      (∫⁻ ts in simplex (cubeBox (m/b₀)) n, f ts * X (tH (w0 m x) ts ev)) =
        ∫⁻ ts, density P (tor Φp S) m b (w0 m x) ev ts * X (tH (w0 m x) ts ev) := by
    rw [← lintegral_indicator (DR.simplex_meas _ n)]
    refine lintegral_congr fun ts => ?_
    unfold density f
    by_cases h : ts ∈ simplex (cubeBox (m/b₀)) n <;> simp [h]
  rw [e,e]
  exact (density_stable pf hd hm P b _ ev).gap costTime_nn ha hm2 P _ ev

end Alter
end FH.DT
#print axioms FH.DT.Alter.gap_poly
