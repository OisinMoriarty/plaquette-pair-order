/- The clock window beats every fixed power. -/
import FH.J15_Two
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


lemma polynomial (h : 0 < P.σ) (A : ℝ) :
    Tendsto (fun d : ℝ => d^A*qAp P d) atTop (𝓝 0) := by
  have u := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A/(4*P.σ)) 1 one_pos).comp
    (tendsto_rpow_atTop (show 0 < 4 * P.σ by positivity))
  refine u.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  simp only [Function.comp,qAp,neg_one_mul,← Real.rpow_mul hd.le]
  rw [show 4*P.σ * (A/(4*P.σ)) = A by field_simp]

lemma fast (h : 0 < P.σ) (C : ℝ) :
    Tendsto (fun d : ℝ => C*d^4*qAp P d) atTop (𝓝 0) := by
  have u := (polynomial h 4).const_mul C
  simpa only [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    mul_zero,mul_assoc] using u

lemma side_growth (R : Run A P₀ c) (j : ℕ) : Tendsto (fun n => dj (R.D n) j) atTop atTop := by
  refine ((side_top j).comp R.top).congr' ?_
  filter_upwards [J8.side_est R j 0 0 one_pos] with n u
  exact (exact_origin u.1).2.1.symm

lemma rates (R : Run A P₀ c) (j : ℕ) {ε : ℝ} (he : 0 < ε) (X Y : ℝ) :
    ∀ᶠ n in atTop, let d := dj (R.D n) j
      X/d^(3*P₀.σ) ≤ ε ∧ Y*d^4*qAp P₀ d ≤ ε := by
  have σ := (J8.exps R).2.2.1
  have hi := (tendsto_rpow_atTop (show 0 < 3*P₀.σ by positivity)).eventually_ge_atTop (X/ε)
  have u := side_growth R j
  filter_upwards [u.eventually hi, u.eventually ((fast σ Y).eventually (ge_mem_nhds he)),
    u.eventually (eventually_gt_atTop (0:ℝ))] with n hx hy hd
  exact ⟨(div_le_iff₀ (by positivity)).2 (by rw [mul_comm]; exact (div_le_iff₀ he).1 hx),hy⟩

end FH.J16
#print axioms FH.J16.rates
