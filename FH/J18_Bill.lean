/- The gap gain beats the number of labels, the activity and the
   price of inserting the marked moves. -/
import FH.J18_Witness
import FH.J17_Cube
import FH.DT_Outer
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

lemma legal_mv (h : Legal (FHG.tbox m m) ev) : ∀ i, FH.DT.Mv m (ev i) := by
  intro i
  have k := h i
  cases e : ev i with
  | pin => rw [e] at k; cases k.2
  | move x o a b a' b' => rw [e] at k; exact ⟨x,o,a,b,a',b',rfl,k.1.1,k.1.2.2⟩

lemma total (m n : ℕ) :
    (∑' ev : Fin n → FreeEvent, FH.HX.Sh.ind (Legal (FHG.tbox m m) ev)) ≤
      er ((528 * (m:ℝ)^2)^n) := by
  refine le_trans (ENNReal.tsum_le_tsum fun ev => ?_) (FH.DT.mv_sum_k m n)
  by_cases h : Legal (FHG.tbox m m) ev
  · rw [ind_t h,ind_t (legal_mv h)]
  · rw [ind_f h];exact zero_le _

lemma int_toll (E : ℝ) (hm : 0 < m) (n : ℕ) (ev : Fin n → FreeEvent) :
    (∫⁻ t in Sx 0 m n, toll E n t ev) ≤
      er (Real.exp (-E/4))^n * (er (Real.exp m) * er 3^n) := by
  unfold toll
  have z : Measurable (fun t : Fin n → ℝ => Gg 1 0 t) := (Gg_meas 1 n).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ z]
  refine mul_le_mul_left' ?_ _
  simpa only [sub_zero, one_mul, div_one, mul_one, show (1:ℝ) + 2 = 3 by norm_num] using
    Gint (q:=1) (l:=1) one_pos one_pos m n 0 (by exact_mod_cast hm)

def price (r d E : ℝ) := r * (528*d^2) * Real.exp (-E/4) * 3

lemma term {E : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (p : price r m E ≤ 1/2) (n : ℕ) :
    er (r^n) * (∑' ev : Fin n → FreeEvent, FH.HX.Sh.ind (Legal (FHG.tbox m m) ev) *
      ∫⁻ ts in Sx 0 m n, toll E n ts ev) ≤ er (Real.exp m * (1/2)^n) := by
  refine le_trans (mul_le_mul_left' (ENNReal.tsum_le_tsum fun ev =>
    mul_le_mul_left' (int_toll E hm n ev) _) _) ?_
  rw [ENNReal.tsum_mul_right]
  refine le_trans (mul_le_mul_left' (mul_le_mul_right' (total m n) _) _) ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have u : 0 ≤ price r m E := by unfold price; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u p n) (Real.exp_pos _).le)
  unfold price
  simp only [mul_pow]
  exact le_of_eq (by ac_rfl)

theorem bill_est {E : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (p : price r m E ≤ 1/2) :
    bill m r (toll E) ≤ er (Real.exp (m+1)) := by
  refine (ENNReal.tsum_le_tsum (term hm hr p)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_two.mul_left _),tsum_mul_left,tsum_geometric_two, Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)

end FH.J18
#print axioms FH.J18.bill_est
