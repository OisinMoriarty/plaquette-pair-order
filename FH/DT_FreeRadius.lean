/-
Choose the leaf cap on the patch scale and keep the pressure error homogeneous in that scale.
-/
import FH.DT_FreeInside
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

namespace Free
open Classical FH.BR FH.F4 FH.HX.Cu.KQ Partition Inspect Exam Temporal
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k l : ℕ} {Φ : FHG.MPot} {w v : Word} {lam : Record}
variable {L ℓ : List Ev} {b : V3_D} {π : List Timed} {u : ℕ → ℝ} {T : Finset ℕ}
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {z : State} {i : ι}
variable {C τ e q : ℝ}
variable {R : Box} {F : List Ev → ℝ}
variable {a D Cp Cb M H r w0 σ : ℝ}
open Oct Mirror
variable {j : ℕ} {p : Pad} {cμ cp : ℝ}
variable {x y : ℤ} {v : Site} {t g : ℝ}

def ratio (k : ℕ) := 16*(2:ℝ)^(k+1)

theorem ratio_low (k : ℕ) : 16 ≤ ratio k := by
  unfold ratio
  have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k+1)
  linarith

theorem ratio_pos (k : ℕ) : 0 < ratio k := lt_of_lt_of_le (by norm_num) (ratio_low k)

theorem step_exists (h : 256 * ratio k ≤ r) :
    ∃ j : ℕ, 8 ≤ j ∧ ratio k * (2:ℝ)^j ≤ r ∧ r ≤ (2 * ratio k) * (2:ℝ)^j := by
  have ht := ratio_pos k
  let x := ⌊r / ratio k⌋₊
  have h1 : (256:ℝ) ≤ r / ratio k := (le_div_iff₀ ht).mpr h
  have h2 : 2^8 ≤ x := Nat.le_floor (by norm_num; exact h1)
  have h3 : 0 ≤ r / ratio k := by linarith
  have h4 : (2:ℝ)^Nat.log 2 x ≤ (x:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have h5 := (Nat.floor_lt h3).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x)
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ] at h5
  refine ⟨Nat.log 2 x,Nat.le_log_of_pow_le (by decide) h2,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ht).mp (h4.trans (Nat.floor_le h3))
  · linarith [(div_lt_iff₀ ht).mp h5]

theorem step_four (h : ratio k * (2:ℝ)^j ≤ r) : 4 * (2:ℝ)^j ≤ r := by
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 16).trans (ratio_low k)) (by positivity)

theorem step_room (h : ratio k * (2:ℝ)^j ≤ r) (hi : 8 ≤ j) :
    (2:ℝ)^j + 17 ≤ r / 2^(k+1) / 4 := by
  have a : (256:ℝ) ≤ 2^j := by
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
  have b : 4 * (2:ℝ)^j ≤ r / 2^(k+1) / 4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by positivity)]
    unfold ratio at h
    linarith
  linarith

theorem drift_one (hσ : 0 ≤ σ) (hr : 1 ≤ r) : 1 ≤ r*drift σ r := by
  have h : 0 < r := zero_lt_one.trans_le hr
  rw [drift,Real.rpow_sub_one h.ne',mul_div_cancel₀ _ h.ne']
  exact Real.one_le_rpow hr hσ

theorem drift_change {U : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hU : 1 ≤ U)
    (hn : 0 < g) (le : g ≤ r) (lt : r ≤ U*g) :
    a^2 + drift σ g ≤ U*(a^2 + drift σ r) := by
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) hU) ?_
  rw [drift,drift,Real.rpow_sub_one hn.ne',Real.rpow_sub_one hr.ne',← mul_div_assoc,
      div_le_div_iff₀ hn hr]
  have h := Real.rpow_le_rpow hn.le le hσ
  calc
    _ ≤ r^σ * r := mul_le_mul_of_nonneg_right h hr.le
    _ ≤ r^σ * (U*g) := mul_le_mul_of_nonneg_left lt (by positivity)
    _ = _ := by ring

theorem drift_scale (hσ : 0 ≤ σ) (hr : 1 ≤ r)
    (h : ratio k * (2:ℝ)^j ≤ r) (u : r ≤ (2 * ratio k) * (2:ℝ)^j) :
    a^2 + drift σ ((2:ℕ)^j) ≤ (2 * ratio k) * (a^2 + drift σ r) := by
  push_cast
  refine drift_change hσ (zero_lt_one.trans_le hr) ?_ (by positivity) ?_ u
  · linarith [ratio_low k]
  · linarith [step_four h,show 0 < (2:ℝ)^j by positivity]

end Free
end FH.DT
#print axioms FH.DT.Free.step_exists
#print axioms FH.DT.Free.drift_scale

