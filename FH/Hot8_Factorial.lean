/-
FH.Hot8_Factorial. Factorial bound for a cell, pricing both orientations and each possible origin.
-/
import FH.Hot8_Pack
import FH.DT_Factorial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Hot8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

def price (r : ℝ) := 3168*r
theorem class_term (Q : Box) (hr : 0 ≤ r) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n,
      HX.Sh.ind (∀ x ∈ ms ts ev, cls z x.1 x.2) * paid r F z (ms ts ev)) ≤
    F z n * er ((price r)^n / n.factorial) := by
  let κ : FreeEvent → ℝ≥0∞ := fun e => if e ∈ BR.evs (sites z.1) then er (r) else 0
  have hκ : (∑' e, κ e) ≤ er (1584 * r) := by
    rw [tsum_eq_sum (s := BR.evs (sites z.1)) (fun e h => if_neg h),
      Finset.sum_congr rfl (fun e h => if_pos h),Finset.sum_const,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hr)
    have h := BR.evs_card (sites z.1)
    have m : (sites z.1).card ≤ 3 := by
      unfold sites
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
    exact_mod_cast (show (BR.evs (sites z.1)).card ≤ 1584 by omega)
  let a : ℝ := z.2 - (1:ℝ)
  let b : ℝ := z.2 + (1:ℝ)
  have hv : volume (Sx a b n) ≤ er ((2:ℝ)^n / n.factorial) := by
    simpa only [show b-a = 2 by unfold b a; ring] using Sx_vol (show a < b by unfold a b; linarith) n
  refine le_trans (b := ∑' ev : Fin n → FreeEvent, ∫⁻ _ts in Sx a b n, F z n * ∏ i, κ (ev i)) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_indicator (Sx_meas _ _ _),← lintegral_indicator (Sx_meas _ _ _)]
    refine lintegral_mono fun ts => ?_
    by_cases h : ts ∈ Sx Q.t0 Q.t1 n
    swap
    · rw [Set.indicator_of_notMem h]; exact zero_le _
    rw [Set.indicator_of_mem h]
    by_cases p : ∀ x ∈ ms ts ev, cls z x.1 x.2
    swap
    · rw [ind_f p,zero_mul]; exact zero_le _
    have g : ∀ i, cls z (ts i) (ev i) := ms_forall.1 p
    have t : ts ∈ Sx a b n := ⟨h.1,fun i => by
      have ht := Int.floor_eq_iff.mp (g i).choose_spec.2
      exact ⟨by unfold a;linarith [ht.1],ht.2⟩⟩
    rw [Set.indicator_of_mem t,ind_t p,one_mul,paid,card_ms]
    simp only [κ,if_pos (cls_mem (g _)),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_pow hr]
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

theorem class_le (Q : Box) (hr : 0 ≤ r) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) :
    oneCell Q r F z ≤ ∑' n : ℕ, F z n * er ((price r)^n / n.factorial) :=
  ENNReal.tsum_le_tsum (class_term Q hr _ _)

#print axioms class_le
end FH.Hot8
