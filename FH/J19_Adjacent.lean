/- Charge each clock gap to the next parent gap after the first
   crossing. The same parent gap is charged at most once. -/
import FH.J18_Gap
import FH.J16_Law
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J19
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}

open FH.J18 (fee billG penalty Paid Scope coef scale)
open FH.HX.Cu.J9 (cross)
open FHGR (nx gs gs_cons gaps_sorted)
variable {E H U : ℝ} {y : Ev}

lemma fee_down {t u : ℝ} (ht : 0 < t) (h : t ≤ u) :
    fee E u ≤ fee E t :=
  max_le_max le_rfl (Real.log_le_log (div_pos (Real.exp_pos _) (ht.trans_le h))
    (div_le_div_of_nonneg_left (Real.exp_pos _).le ht h))

lemma nx_le (s : Srt (y :: ℓ)) (p : Ev → Bool) :
    nx (fee E) y.1 ((ℓ.filter p).map Prod.fst) ≤ nx (fee E) y.1 (ℓ.map Prod.fst) := by
  cases ℓ with
  | nil => exact le_rfl
  | cons x L =>
    cases e : (x :: L).filter p with
    | nil => exact J18.fee_nn _ _
    | cons z l =>
      have h : z ∈ x :: L := (List.mem_filter.mp (show z ∈ (x :: L).filter p by
        rw [e];exact List.mem_cons_self)).1
      refine fee_down (sub_pos.mpr ((List.pairwise_cons.mp s).1 _ List.mem_cons_self))
        (sub_le_sub ?_ le_rfl)
      rcases List.mem_cons.mp h with rfl|h
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp s).2).1 _ h).le

def tagged (E : ℝ) (tag : FreeEvent → Prop) : List Ev → ℝ≥0∞
  | [] => 0
  | x :: ℓ => FH.HX.Sh.ind (tag x.2) * er (nx (fee E) x.1 (ℓ.map Prod.fst)) + tagged E tag ℓ

lemma nx_nn (E t : ℝ) (l : List ℝ) : 0 ≤ nx (fee E) t l := by
  cases l; exact le_rfl;exact J18.fee_nn _ _

lemma bill_nonneg (E : ℝ) (ℓ : List Ev) : 0 ≤ billG E ℓ := by
  unfold billG
  induction ℓ with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [List.map_cons,gs_cons]; exact add_nonneg (nx_nn _ _ _) ih

lemma bill_cons (E : ℝ) (y : Ev) (ℓ : List Ev) :
    er (billG E (y :: ℓ)) = er (nx (fee E) y.1 (ℓ.map Prod.fst)) + er (billG E ℓ) := by
  rw [← ENNReal.ofReal_add (nx_nn _ _ _) (bill_nonneg _ _)]
  unfold billG;rw [List.map_cons,gs_cons]

lemma tally (tag : FreeEvent → Prop) (b : ∀ t e, Kc B t e → tag e)
    (s : Srt ℓ) :
    er (billG E (cross B ℓ)) ≤ tagged E tag ℓ := by
  induction ℓ with
  | nil => simp [cross,tagged,billG,gs]
  | cons y ℓ ih =>
    have h := ih (List.pairwise_cons.mp s).2
    rw [tagged,cross,List.filter_cons]
    by_cases v : Kc B y.1 y.2
    · rw [if_pos (decide_eq_true v),bill_cons,ind_t (b _ _ v),one_mul]
      exact add_le_add (ENNReal.ofReal_le_ofReal (nx_le s _)) h
    · rw [if_neg (by simp [v])]
      exact h.trans le_add_self

end FH.J19
#print axioms FH.J19.tally
