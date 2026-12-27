/- Mean cost for Test 3 of the exposed core. -/
import FH.J16_Planes
import FH.D_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}


lemma bill_meas (q x : ℝ) (ℓ : List Ev) : Measurable (fun t => bill q x t ℓ) := by
  induction ℓ with
  | nil => simp [bill]
  | cons y ℓ ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    exact (show Measurable (fun t => spot q (y.1-x) t)
      from spot_meas q measurable_const measurable_id).add ih

lemma int_bad (hb : 0 < P.B) (hs : (P.B:ℝ) ≤ Q.s)
    (k cp : ℕ) (o : Site) (i : Draw Q.s k cp) (ℓ : List Ev) :
    (∫⁻ t in phases, bad P Q k cp o i t ℓ) ≤ er (4*Q.s*qAp P Q.s) * J14.length ℓ := by
  have b : 1 ≤ (P.B:ℝ) := by exact_mod_cast hb
  have s := b.trans hs
  have h := (two_pow_lastLevel_le hb hs).trans (div_le_self (zero_le_one.trans s) b)
  have q : 0 ≤ qAp P Q.s := (Real.exp_pos _).le
  unfold bad
  rw [lintegral_finset_sum _ (fun _ _ => bill_meas _ _ _)]
  refine (Finset.sum_le_sum (fun _ _ => bill_int _ _ ℓ)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  refine mul_le_mul_right' ?_ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.card_range]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h q,mul_le_mul_of_nonneg_right s q]

lemma bad_cost (s : Sample P₀ c S Q a b lam C) (hb : 0 < S.P.B) (le : (S.P.B:ℝ) ≤ Q.s)
    (k cp : ℕ) (o : Site) :
    J12.Cost S b Q lam (bad S.P Q k cp o)
      (er (8 * J14.rate P₀ c C * Q.s^4 * qAp P₀ Q.s)) := by
  have q : 0 < qAp S.P Q.s := Real.exp_pos _
  have p := zero_lt_one.trans_le s.size
  have h := length_cost s _ (bad_joint S.P Q k cp o) (int_bad hb le k cp o)
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  convert h using 2
  unfold qAp
  rw [s.ok.same.σ];ring

end FH.J16
#print axioms FH.J16.bad_cost
