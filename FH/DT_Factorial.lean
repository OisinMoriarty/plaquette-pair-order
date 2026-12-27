/-
Each selected class has time width one and at most 528 labels. Its k-event coefficient carries the full k! denominator.
-/
import FH.DT_Gen
import FH.DT_Activity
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def price (P : Params) (m : ℕ) := 1056 * rate P m
theorem price_pos (P : Params) (m : ℕ) : 0 < price P m := by
  unfold price; have := rate_pos P m; positivity

theorem class_term (P : Params) (m : ℕ) (F : CellT → ℕ → ℝ≥0∞) (z : CellT) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx 0 m n,
      HX.Sh.ind (∀ x ∈ ms ts ev, cls m z x.1 x.2) * paid P m F z (ms ts ev)) ≤
    F z n * er ((price P m)^n / n.factorial) := by
  let κ : FreeEvent → ℝ≥0∞ := fun e => if e ∈ BR.evs {z.1} then er (rate P m) else 0
  have y := rate_pos P m
  have hκ : (∑' e, κ e) ≤ er (528 * rate P m) := by
    rw [tsum_eq_sum (s := BR.evs {z.1}) (fun e h => if_neg h),
      Finset.sum_congr rfl (fun e h => if_pos h),Finset.sum_const,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ y.le)
    have h := BR.evs_card {z.1}
    simp only [Finset.card_singleton,mul_one] at h
    exact_mod_cast h
  let a : ℝ := z.2 - (1:ℝ)
  let b : ℝ := z.2 + (1:ℝ)
  have hv : volume (Sx a b n) ≤ er ((2:ℝ)^n / n.factorial) := by
    simpa only [show b-a = 2 by unfold b a; ring] using Sx_vol (show a < b by unfold a b; linarith) n
  refine le_trans (b := ∑' ev : Fin n → FreeEvent, ∫⁻ _ts in Sx a b n, F z n * ∏ i, κ (ev i)) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_indicator (Sx_meas _ _ _),← lintegral_indicator (Sx_meas _ _ _)]
    refine lintegral_mono fun ts => ?_
    by_cases h : ts ∈ Sx 0 m n
    swap
    · rw [Set.indicator_of_notMem h]; exact zero_le _
    rw [Set.indicator_of_mem h]
    by_cases p : ∀ x ∈ ms ts ev, cls m z x.1 x.2
    swap
    · rw [ind_f p,zero_mul]; exact zero_le _
    have g : ∀ i, cls m z (ts i) (ev i) := ms_forall.1 p
    have t : ts ∈ Sx a b n := ⟨h.1,fun i => ⟨by unfold a; linarith [(g i).2.2.1],(g i).2.2.2⟩⟩
    rw [Set.indicator_of_mem t,ind_t p,one_mul,paid,card_ms]
    simp only [κ,if_pos (cls_mem (g _)),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_pow y.le]
    exact le_rfl
  · simp only [setLIntegral_const,mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,BR.tsum_fin_prod κ n]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul' (pow_le_pow_left₀ (zero_le _) hκ n) hv).trans
      (le_of_eq ?_)) (zero_le _)
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold price
    rw [← mul_div_assoc,← mul_pow]
    congr 2
    ring

theorem class_le (P : Params) (m : ℕ) (F : CellT → ℕ → ℝ≥0∞) (z : CellT) :
    oneCell P m F z ≤ ∑' n : ℕ, F z n * er ((price P m)^n / n.factorial) :=
  ENNReal.tsum_le_tsum (class_term _ _ _ _)
end Charge
end FH.DT
#print axioms FH.DT.Charge.class_le
