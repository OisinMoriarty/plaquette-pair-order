/- Transfer any exponential moment at zero to a field b using
   just an upper bound at 2b. -/
import FH.J17_Coupon
import FH.J11_Function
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



lemma half_pay (P : Params) (Φ : MPot) (b : V3_D) (Q : Box) (lam : Record)
    (s : Srt ℓ) (x : ℝ) :
    FH.J11.pay P Φ b Q lam ℓ * er (Real.exp x) ≤ FH.J11.pay P Φ ((2:ℝ) • b) Q lam ℓ +
      FH.J11.pay P Φ 0 Q lam ℓ * er (Real.exp (2*x)) := by
  rcases le_total x (J11.charge P Q lam b ℓ) with h|h
  · refine le_add_right ?_
    rw [two_smul ℝ b, ← FH.J11.pay_tilt P Φ b b Q lam s]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)) _
  · refine le_add_left ?_
    have e := FH.J11.pay_tilt P Φ 0 b Q lam s
    rw [zero_add] at e
    rw [← e,mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))) _

theorem half (sup : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box) (lam : Record) (f : List Ev → ℝ) :
    hist S b Q lam (fun ℓ => er (Real.exp (f ℓ))) ≤ Zfree S ((2:ℝ) • b) .open_ Q lam +
      hist S 0 Q lam (fun ℓ => er (Real.exp (2*f ℓ))) := by
  unfold hist FHG.kernelF Zfree Zcirc kernel
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_add_left (FH.J11.weight_meas sup _ _ _ ev),sup.1]
  refine setLIntegral_mono' (Sx_meas Q.t0 Q.t1 n) fun ts ht => ?_
  have h := half_pay S.P Φ b Q lam (srt_ofFn ev ht.1) (f (lst ts ev))
  change FH.J11.pay _ _ _ _ _ (lst ts ev) * _ ≤ FH.J11.pay _ _ _ _ _ (lst ts ev) +
    FH.J11.pay _ _ _ _ _ (lst ts ev) * _ at h
  simp only [FH.J11.pay_lst] at h
  exact h

end FH.J18
#print axioms FH.J18.half
