/-
FH.Short17_Factorial. One block has the same factorial price for every positive spatial width.
-/
import FH.Short17_Pack
import FH.Short17_Area
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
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

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize price Fits intensity bill_zero bill_nn)
variable {b : ℕ}
theorem class_term (hb : 0 < b) (Q : Box) (hr : 0 ≤ r) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) (n : ℕ) :
    (∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx Q.t0 Q.t1 n,
      HX.Sh.ind (∀ x ∈ ms ts ev, cls b z x.1 x.2) * paid r F z (ms ts ev)) ≤
    F z n * er ((price r)^n / n.factorial) := by
  let κ : FreeEvent → ℝ≥0∞ := fun e => if e ∈ BR.evs (origins b z.1) then er (r) else 0
  have hκ : (∑' e, κ e) ≤ er (1584 * (b:ℝ)^2 * r) := by
    rw [tsum_eq_sum (s := BR.evs (origins b z.1)) (fun e h => if_neg h),
      Finset.sum_congr rfl (fun e h => if_pos h),Finset.sum_const,nsmul_eq_mul,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hr)
    exact_mod_cast budget b z.1
  have h0 : (0:ℝ) < b := by exact_mod_cast hb
  have h2 := sq_pos_of_pos h0
  let a := (z.2 - (1:ℝ))/(b:ℝ)^2
  let j := (z.2 + (1:ℝ))/(b:ℝ)^2
  have hv : volume (Sx a j n) ≤ er (((2:ℝ)/(b:ℝ)^2)^n / n.factorial) := by
    have v : j-a = 2/(b:ℝ)^2 := by unfold j a;ring
    simpa only [v] using Sx_vol (show a < j by unfold a j;gcongr;linarith) n
  refine le_trans (b := ∑' ev : Fin n → FreeEvent, ∫⁻ _ts in Sx a j n, F z n * ∏ i, κ (ev i)) ?_ ?_
  · refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_indicator (Sx_meas _ _ _),← lintegral_indicator (Sx_meas _ _ _)]
    refine lintegral_mono fun ts => ?_
    by_cases h : ts ∈ Sx Q.t0 Q.t1 n
    swap
    · rw [Set.indicator_of_notMem h]; exact zero_le _
    rw [Set.indicator_of_mem h]
    by_cases p : ∀ x ∈ ms ts ev, cls b z x.1 x.2
    swap
    · rw [ind_f p,zero_mul]; exact zero_le _
    have g : ∀ i, cls b z (ts i) (ev i) := ms_forall.1 p
    have t : ts ∈ Sx a j n := ⟨h.1,fun i => by
      have ht := Int.floor_eq_iff.mp (congrArg Prod.snd (g i).2)
      change (z.2:ℝ) ≤ ts i * (b:ℝ)^2 ∧ ts i * (b:ℝ)^2 < z.2+1 at ht
      exact ⟨(div_lt_iff₀ h2).mpr (by linarith [ht.1]),(lt_div_iff₀ h2).mpr ht.2⟩⟩
    rw [Set.indicator_of_mem t,ind_t p,one_mul,paid,card_ms]
    simp only [κ,if_pos (cls_mem hb (g _)),Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_pow hr]
    exact le_rfl
  · simp only [setLIntegral_const,mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,BR.tsum_fin_prod κ n]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul' (pow_le_pow_left₀ (zero_le _) hκ n) hv).trans
      (le_of_eq ?_)) (zero_le _)
    rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold Hot8.price
    rw [← mul_div_assoc,← mul_pow]
    congr 2
    field_simp
    ring

theorem class_le (hb : 0 < b) (Q : Box) (hr : 0 ≤ r) (F : Cell → ℕ → ℝ≥0∞) (z : Cell) :
    oneCell b Q r F z ≤ ∑' n : ℕ, F z n * er ((price r)^n / n.factorial) :=
  ENNReal.tsum_le_tsum (class_term hb Q hr _ _)

#print axioms class_le
end FH.Short17
