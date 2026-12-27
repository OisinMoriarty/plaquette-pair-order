/- The gap threshold absorbs every fixed polynomial rate. -/
import FH.J18_Bill
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J18
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FHGR FH.HX.Ex
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}


lemma rate_bd (P : Params) (hm : 0 < m) :
    rate P m ≤ (P.τ/2*Real.exp 23)*(m:ℝ)^3 := by
  have z : (1:ℝ) ≤ m := by exact_mod_cast hm
  have u := Real.log_nonneg z
  have a := Real.sq_sqrt u
  have t := P.hτ
  rw [FH.DT.Charge.rate, mul_assoc, ← show (Real.exp (Real.log m))^3 = (m:ℝ)^3 by rw [Real.exp_log (by positivity : 0 < (m:ℝ))]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold load
  norm_num
  nlinarith [sq_nonneg (Real.sqrt (Real.log m)-1)]

lemma eventually_price (hs : 0 < P.σ) :
    ∀ᶠ d : ℝ in atTop, price ((P.τ/2*Real.exp 23)*d^3) d (d^(4*P.σ)) ≤ 1/2 := by
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5/(4*P.σ)) (1/4)
    (by norm_num)).comp (tendsto_rpow_atTop (show 0 < 4 * P.σ by positivity))
  have v := (u.const_mul (P.τ/2*Real.exp 23*528*3)).eventually
    (ge_mem_nhds (show P.τ/2*Real.exp 23*528*3*0 < 1/2 by norm_num))
  filter_upwards [v,eventually_gt_atTop (0:ℝ)] with d h hd
  simp only [Function.comp,← Real.rpow_mul hd.le] at h
  rw [show 4*P.σ * (5/(4*P.σ)) = 5 by field_simp,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at h
  unfold price
  rw [show -(d^(4*P.σ))/4 = -(1/4:ℝ)*d^(4*P.σ) by ring]
  linarith

end FH.J18
#print axioms FH.J18.eventually_price
