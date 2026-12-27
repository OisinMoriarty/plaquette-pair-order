/- A marked cell pays only for the translations hitting its plane. -/
import FH.J20_Line
import FH.J20_Expectation
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J20
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)


lemma fee_nn (P : Params) (m n : ℕ) : 0 ≤ DT.Charge.fee P m n := by
  unfold DT.Charge.fee
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

lemma seen_le (reg : Valid Q.L1 ℓ) (hr : Real.exp 1 ≤ threshold P Q.L1)
    (o : Site) (i : Draw Q.s k cp) :
    er (seen P Q k cp o i ℓ) ≤ offered P Q k cp o i ℓ := by
  let v := fun z => if line Q k cp o i z then DT.Charge.fee P Q.L1 (nocc Q.L1 z ℓ) else 0
  have nn (z) : 0 ≤ v z := by unfold v; split;exact fee_nn _ _ _;exact le_rfl
  have t (z) : wsum ℓ (fun e => if key e = z then
      tick (near Q k cp o i e.2 ∧ hot P Q.L1 ℓ e) else 0) ≤ v z := by
    by_cases h : line Q k cp o i z
    · rw [show v z = _ from if_pos h]
      refine le_trans ?_ (hot_cell reg hr z)
      refine wsum_mono fun e _ => ?_
      split
      · rename_i u; exact tick_mono fun w => ⟨u,w.2⟩
      · exact tick_nn _
    · refine le_trans (le_of_eq (wsum_none ?_)) (nn z)
      intro e _
      split
      · rename_i e'
        exact if_neg (fun w => h (e' ▸ line_near w.1))
      · rfl
  have u := Finset.sum_le_sum (s := cells Q.L1) (fun z _ => t z)
  rw [wsum_idx] at u
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal u).trans_eq ?_)
  · refine ENNReal.ofReal_le_ofReal (wsum_mono fun e he => le_of_eq ?_)
    rw [Finset.sum_ite_eq,if_pos (reg.cls_key he).1]
  · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : line Q k cp o i z
    · rw [ind_t h,one_mul];exact congrArg er (if_pos h)
    · rw [ind_f h,zero_mul,show v z = 0 from if_neg h,ENNReal.ofReal_zero]

lemma sum_offered (P : Params) (r : Room Q.s k cp) (o : Site) (ℓ : List Ev) :
    (∑ i, offered P Q k cp o i ℓ) ≤ Fintype.card (Draw Q.s k cp) *
      er (2 * J15.price k cp/Q.s) * er (price P Q.L1 ℓ) := by
  unfold offered J20.price
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg (fun _ _ => fee_nn _ _ _),Finset.mul_sum]
  simp only [← Finset.sum_mul]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_right' (lines r o z) _

lemma avg (s : Scope P₀ c S Q a b lam C U H) (h : Rates S.P Q.L1)
    (r : Room Q.s k cp) (o : Site) :
    J12.Cost S b Q lam (fun i _ => offered S.P Q k cp o i)
      (er (2 * J15.price k cp/Q.s) * er (16 * coef C (U+10) H * scale a Q)) := by
  let y := (Fintype.card (Draw Q.s k cp):ℝ≥0∞) * er (2 * J15.price k cp/Q.s)
  have hy : y ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) ENNReal.ofReal_ne_top
  refine s.toSample.fixed (p := offered S.P Q k cp o) (fun _ _ _ => le_rfl) ?_
  refine (J11.hist_mono (sum_offered _ r o)).trans ?_
  rw [J11.hist_mul hy]
  exact (mul_le_mul_left' (mean s h) y).trans_eq (by unfold y;ring)

end FH.J20
#print axioms FH.J20.avg
