/-
The expected spatial bad-tile volume follows from the trace and crowd estimates alone.
-/
import FH.DT_RowPrice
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

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

variable {d A' C' : ℝ}

variable {Φ : ℕ → History → ℝ} {w : V3_D} {o : Site}

def component (P : Params) (m : ℕ) (hm : 0 < m) (H : ℝ) (j i : ℕ) : Test :=
  fun y h => er (H+2^i) * cutX m hm (trL P (rj m (j+i)) (j+i)) y h
def remains (P : Params) (m : ℕ) (hm : 0 < m) (j n : ℕ) : Test :=
  fun y h => er (2*rj m j) * cutX m hm (extra (cap P m) (j+n)) y h

theorem stream (a : Shape P m) (hd : b₀ ∣ m) (hj : j ≤ lastLevel P.B m)
    (hr : (m:ℝ)^(3*P.σ) ≤ rj m j) (y : Site × ℝ) (h : THist) :
    cutX m hm (bsL P (rj m j) j) y h ≤ er (2/P.h₀) *
      ((∑ i ∈ Finset.range (depth P m j + 1), component P m hm (scale P (depth P m j)) j i y h) +
        remains P m hm j (depth P m j) y h) := by
  have q : (cutBox m hm y).OnLattice := ⟨by simp [cutBox],by simp [cutBox],hd,hd⟩
  have d0 := a.pos
  have z := a.h
  have s := scale_pos a (depth P m j)
  have r := r_pos a j
  have hq : 0 < (cutBox m hm y).s := d0
  refine le_trans (ENNReal.ofReal_le_ofReal (bs_le hq q s (true_times _ _ _) z (depth_rest a hj hr))) ?_
  change er (2/P.h₀ * sumCost P m (scale P (depth P m j)) (cap P m) j (depth P m j)
    (cutBox m hm y) (cutRec m y h)) ≤ _
  have fn (i : ℕ) : 0 ≤ (scale P (depth P m j)+2^i) *
      trL P (rj m (j+i)) (j+i) (cutBox m hm y) (cutRec m y h) :=
    mul_nonneg (by positivity) (trL_nn (r_pos a _).le)
  rw [ENNReal.ofReal_mul (by positivity),sumCost,ENNReal.ofReal_add
    (Finset.sum_nonneg fun i _ => fn i) (mul_nonneg (by positivity) (extra_nn _ _ _ _)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => fn i),ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg (fun t => er (2/P.h₀)*(t + remains P m hm j (depth P m j) y h))
    (Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (by positivity)))

theorem jm_component {i : ℕ} : JM (component P m hm H j i) := jm_tr.smul _

theorem components_mix (a : Shape P m) (ms : MeasT Φ m) (hj : j ≤ lastLevel P.B m)
    (hA : 0 ≤ A') (ht : ∀ k ≤ lastLevel P.B m,
      mix P Φ m w o (cutX m hm (trL P (rj m k) k)) ≤ er (C * share P m A' k) * Zper P Φ m w) :
    mix P Φ m w o (fun y h => ∑ i ∈ Finset.range (depth P m j+1),
      component P m hm (scale P (depth P m j)) j i y h) ≤
    er (((depth P m j:ℝ)+1)*((scale P (depth P m j)+1)*|C| * spill P m A' j)) *
      Zper P Φ m w := by
  have s := scale_pos a (depth P m j)
  have f := spill_nn a hA j
  rw [mix_sum ms _ (component P m hm (scale P (depth P m j)) j) (fun _ _ => jm_component)]
  refine er_sum (fun _ => (scale P (depth P m j)+1)*|C| * spill P m A' j)
    (fun _ _ => by positivity) (fun i hi => ?_) ?_
  · have v := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have u := depth_last hj
    unfold component
    rw [mix_smul _ ENNReal.ofReal_ne_top]
    exact er_smul (by positivity) (ht (j+i) (by omega)) (price_tr a hA C v s.le)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    exact le_rfl

theorem remains_mix (a : Shape P m) (hd : b₀ ∣ m) (ms : MeasT Φ m)
    (hj : j ≤ lastLevel P.B m) (hA : 0 ≤ A')
    (hc : ZperF P Φ m w (crowdX P m) ≤ er (C'*(m:ℝ)^(2*P.δ)*A') * Zper P Φ m w) :
    mix P Φ m w o (remains P m hm j (depth P m j)) ≤
      er (12*b₀*|C'| * spill P m A' j) * Zper P Φ m w := by
  unfold remains
  rw [mix_smul _ ENNReal.ofReal_ne_top]
  have r := r_pos a j
  have d0 := a.pos
  refine le_trans (mul_le_mul_left' (extra_mix hd hm o ms a.thr a.B a.side (depth_last hj)) _) ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact er_smul (by positivity) hc (price_ex a hA C' j)

theorem bs_mix (a : Shape P m) (hd : b₀ ∣ m) (ms : MeasT Φ m) (hj : j ≤ lastLevel P.B m)
    (hA : 0 ≤ A') (ht : ∀ k ≤ lastLevel P.B m,
      mix P Φ m w o (cutX m hm (trL P (rj m k) k)) ≤ er (C * share P m A' k) * Zper P Φ m w)
    (hc : ZperF P Φ m w (crowdX P m) ≤ er (C'*(m:ℝ)^(2*P.δ)*A') * Zper P Φ m w) :
    mix P Φ m w o (cutX m hm (bsL P (rj m j) j)) ≤
      er (coef P.h₀ C C' * (1+Real.log m)^2 * spill P m A' j) * Zper P Φ m w := by
  have s := scale_pos a (depth P m j)
  have f := spill_nn a hA j
  have t := a.h
  rcases le_total (rj m j) ((m:ℝ)^(3*P.σ)) with hr|hr
  · refine le_trans (mix_mono (Y:=fun y h => er (6*(m:ℝ)^(2+5*P.σ)) * 1) (fun y h => ?_)) ?_
    · rw [mul_one]
      exact ENNReal.ofReal_le_ofReal (small a hr _ _)
    · rw [mix_smul _ ENNReal.ofReal_ne_top (fun _ _ => 1),mix_hist hd hm,ZperF_one]
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
      have u : 1 ≤ (1+Real.log m)^2 := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg a.one))
      have v := coef_ge a C C'
      have r := r_pos a j
      have d0 := a.pos
      exact mul_le_mul (v.trans (le_mul_of_one_le_right (by linarith) u))
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)
  · refine le_trans (mix_mono (stream a hd hj hr)) ?_
    rw [mix_smul _ ENNReal.ofReal_ne_top,mix_add ms
      (JM.sum _ (X:=component P m hm (scale P (depth P m j)) j) (fun _ _ => jm_component))]
    exact er_smul (by positivity) (er_pair (by positivity) (components_mix a ms hj hA ht)
      (by positivity) (remains_mix a hd ms hj hA hc)) (price_all a C C' hj hA)

end Rows
end FH.DT
#print axioms FH.DT.Rows.bs_mix

