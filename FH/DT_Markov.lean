/-
Weighted Markov bounds, levelwise trace and bad-volume expectations, summed over all dyadic levels.
-/
import FH.DT_Shape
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

open Classical
variable {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m}
    {w : V3_D} {o : Site} {C R T η : ℝ}

theorem er_smul {X Z : ℝ≥0∞} {r A L : ℝ} (hr : 0 ≤ r) (hX : X ≤ er A * Z) (h : r*A ≤ L) :
    er r * X ≤ er L * Z := by
  refine (mul_le_mul_left' hX _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul hr]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _

theorem er_markov {X Z : ℝ≥0∞} {r A L : ℝ} (hr : 0 < r) (hX : X ≤ er A * Z) (h : A ≤ L*r) :
    er r⁻¹ * X ≤ er L * Z :=
  er_smul (by positivity) hX (by rw [← div_eq_inv_mul,div_le_iff₀ hr]; exact h)

theorem er_sum {ι : Type} {s : Finset ι} {X : ι → ℝ≥0∞} {Z : ℝ≥0∞} (f : ι → ℝ)
    (nf : ∀ i ∈ s, 0 ≤ f i) (hX : ∀ i ∈ s, X i ≤ er (f i) * Z) {L : ℝ} (h : ∑ i ∈ s, f i ≤ L) :
    ∑ i ∈ s, X i ≤ er L * Z := by
  refine (Finset.sum_le_sum hX).trans ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg nf]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _

theorem er_pair {X Y Z : ℝ≥0∞} {A B : ℝ} (ha : 0 ≤ A) (hX : X ≤ er A * Z)
    (hb : 0 ≤ B) (hY : Y ≤ er B * Z) :
    X + Y ≤ er (A+B) * Z := by
  rw [ENNReal.ofReal_add ha hb,add_mul]; exact add_le_add hX hY

def chooseCH (C R η : ℝ) : ℝ := (|C|+1) * (R+1) / η
theorem ch_pos (hR : 0 ≤ R) (hη : 0 < η) : 0 < chooseCH C R η := by unfold chooseCH; positivity

theorem trace_level (hT : 0 < T) (hR : 0 ≤ R) (hη : 0 < η)
    (mo : Moments P Φ m hm w o (R*T) C)
    {j : ℕ} (hj : j ∈ levels P m)
    (h : rj m j / m * (R*T) + (m : ℝ)^2 * (rj m j)^P.σ ≤ (R+1) * trRate j P.σ m * T) :
    er ((chooseCH C R η * T)⁻¹) * mix P Φ m w o (cutX m hm (trL P (rj m j) j)) ≤
    er (η * trRate j P.σ m) * Zper P Φ m w := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r0 : 0 < rj m j := by unfold rj; positivity
  refine er_markov (mul_pos (ch_pos hR hη) hT)
    (mo.tile j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))).1 ?_
  refine le_trans (mul_le_mul (show C ≤ |C|+1 by linarith [le_abs_self C]) h (by positivity) (by positivity)) ?_
  unfold chooseCH
  field_simp
  exact le_rfl

theorem bad_cost {d r σ : ℝ} (hd : 1 ≤ d) (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hR : 0 ≤ R) (hr : 0 < r) (hle : r ≤ d) (C : ℝ) :
    let M := |C| * (1+Real.log d)^2 * (d^(3*(σ/8)) * (r/d) * (R*T) + d^(2+5*σ))
    0 ≤ M ∧
    C * (1+Real.log d)^2 * (d^(3*(σ/8)) * (r/d) * (R*T) + d^(2+5*σ)) ≤ M ∧
    C * (d^(3*(σ/8)) * (r/d) * (R*T) + d^2*r^σ) ≤ M := by
  have d0 : 0 < d := by linarith
  have k : d^2*r^σ ≤ d^(2+5*σ) := by
    calc
      _ ≤ d^2*d^σ := by gcongr
      _ = d^(2+σ) := by rw [Real.rpow_add d0,Real.rpow_two]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd (by linarith)
  have m : 1 ≤ (1+Real.log d)^2 := one_le_pow₀ (by linarith [Real.log_nonneg hd])
  dsimp only
  refine ⟨by positivity,?_,?_⟩
  · gcongr; exact le_abs_self C
  · refine mul_le_mul ?_ (add_le_add le_rfl k) (by positivity) (by positivity)
    exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) m)


theorem bad_level (hT : 0 < T) (hR : 0 ≤ R) (hσ : 0 ≤ P.σ) (ms : MeasT Φ m)
    (mo : Moments P Φ m hm w o (R*T) C)
    {j : ℕ} (hj : j ∈ levels P m)
    (h : bdCost C P.σ m T R (rj m j) ≤ η * dx P.σ m * quota P.σ m T (rj m j)) :
    er ((quota P.σ m T (rj m j))⁻¹) * mix P Φ m w o (cutX m hm (bdL P (rj m j) j)) ≤
    er (η * dx P.σ m) * Zper P Φ m w := by
  have d1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have d0 : (0 : ℝ) < m := by linarith
  set r := rj m j
  have r0 : 0 < r := by unfold r rj; positivity
  have rl : r ≤ m := div_le_self d0.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  refine er_markov (quota_pos d0 hT r0) ?_ h
  have z : mix P Φ m w o (cutX m hm (bdL P r j)) ≤
      mix P Φ m w o (cutX m hm (bsL P r j)) + mix P Φ m w o (cutX m hm (btL P r j)) := by
    rw [← mix_add ms jm_bs]
    refine mix_mono fun y a => ?_
    unfold cutX
    exact (ENNReal.ofReal_le_ofReal (bd_le r0.le (fun U hu => level_width hu) y a)).trans
      ENNReal.ofReal_add_le
  obtain ⟨_,t,s⟩ := mo.tile j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
  obtain ⟨mn,ls,lt⟩ := bad_cost d1 hσ hT.le hR r0 rl C
  have e := er_pair mn (s.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ls) _))
    mn (t.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal lt) _))
  refine z.trans (e.trans ?_)
  unfold bdCost
  apply mul_le_mul_right'
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem tx_cost (hT : 0 < T) (hR : 0 ≤ R) (hη : 0 < η) (ms : MeasT Φ m)
    (mo : Moments P Φ m hm w o (R*T) C)
    (n : (lastLevel P.B m + 1 : ℝ) * dx P.σ m ≤ 1)
    (h : ∀ j, rj m j / m * (R*T) + (m : ℝ)^2 * (rj m j)^P.σ ≤ (R+1) * trRate j P.σ m * T) :
    mix P Φ m w o (tx P m hm (chooseCH C R η) T) ≤ er (3*η) * Zper P Φ m w := by
  unfold tx
  rw [mix_sum ms _ (fun j y a => er ((chooseCH C R η * T)⁻¹) * cutX m hm (trL P (rj m j) j) y a)
    (fun _ _ => jm_tr.smul _)]
  refine er_sum (fun j => η * trRate j P.σ m) (fun _ _ => by unfold trRate dx; positivity) ?_ ?_
  · intro i hi
    dsimp only
    rw [mix_smul _ ENNReal.ofReal_ne_top]
    exact trace_level hT hR hη mo hi (h i)
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (show (∑ i ∈ levels P m, trRate i P.σ m) ≤ 3 from ?_) hη.le).trans_eq (mul_comm _ _)
    unfold trRate levels
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    have g := summable_geometric_two.sum_le_tsum (Finset.range (lastLevel P.B m+1)) (fun i _ => by positivity)
    rw [tsum_geometric_two] at g
    linarith

theorem bx_cost (hT : 0 < T) (hR : 0 ≤ R) (hη : 0 < η) (hσ : 0 ≤ P.σ) (ms : MeasT Φ m)
    (mo : Moments P Φ m hm w o (R*T) C)
    (n : (lastLevel P.B m + 1 : ℝ) * dx P.σ m ≤ 1)
    (h : ∀ r > 0, bdCost C P.σ m T R r ≤ η * dx P.σ m * quota P.σ m T r) :
    mix P Φ m w o (bx P m hm T) ≤ er η * Zper P Φ m w := by
  have d0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold bx
  rw [mix_sum ms _ (fun j y a => er ((quota P.σ m T (rj m j))⁻¹) * cutX m hm (bdL P (rj m j) j) y a)
    (fun _ _ => jm_bd.smul _)]
  refine er_sum (fun _ => η * dx P.σ m) (fun _ _ => by unfold dx; positivity) ?_ ?_
  · intro i hi
    dsimp only
    rw [mix_smul _ ENNReal.ofReal_ne_top]
    exact bad_level hT hR hσ ms mo hi (h _ (by unfold rj; positivity))
  · unfold levels
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_left n hη.le]

end FH.DT
#print axioms FH.DT.tx_cost
#print axioms FH.DT.bx_cost

