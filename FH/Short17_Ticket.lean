/-
FH.Short17_Ticket. A bill for every crowded block and its sublist of moves.
-/
import FH.Short17_Pack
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
open FH.Hot8 (prize bill price Fits intensity bill_zero bill_nn)
variable {b : ℕ}

def cost (b : ℕ) (S : Finset Cell) (T : ℝ) (M : Multiset Ev) : ℝ :=
  ∑ z ∈ S, Hot8.bill T (nocc b z M)

def ticket (b : ℕ) (T : ℝ) (I : Finset Cell) (M : Multiset Ev) :=
  HX.Sh.ind (∀ x ∈ M, sel b I x.1 x.2) * pack b I (prize T) M

def prizes (b : ℕ) (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :=
  ∑ I ∈ S.powerset, ticket b T I M

lemma ticket_mm (T : ℝ) (I : Finset Cell) : MM (ticket b T I) :=
  MM.indmul (pack_mm I (prize T)) (sel_meas b I)

lemma prizes_mm (S : Finset Cell) (T : ℝ) : MM (prizes b S T) :=
  fun n e => Finset.measurable_sum _ (fun I _ => ticket_mm (b:=b) T I n e)

def chosen (b : ℕ) (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :=
  S.filter fun z => T < (nocc b z M:ℝ)

lemma take_all (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    chosen b S T M ∈ S.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)

lemma prize_eq (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    er (Real.exp (cost b S T M/4)) = pack b (chosen b S T M) (prize T) M := by
  have e : ∑ z ∈ chosen b S T M, Hot8.bill T (nocc b z M) = cost b S T M :=
    Finset.sum_filter_of_ne fun z _ h => by by_contra k;exact h (if_neg k)
  rw [← e,Finset.sum_div,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun z hz => (if_pos (Finset.mem_filter.mp hz).2).symm

lemma prizes_of (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    er (Real.exp (cost b S T M/4)) ≤
      prizes b S T (M.filter fun x => sel b (chosen b S T M) x.1 x.2) := by
  let I := chosen b S T M
  let p := fun x : Ev => sel b I x.1 x.2
  have q : ∀ x ∈ M.filter p, sel b I x.1 x.2 := fun _ h => (Multiset.mem_filter.mp h).2
  have t : ∀ x ∈ M.filter (fun x => ¬ p x), ¬sel b I x.1 x.2 :=
    fun _ h => (Multiset.mem_filter.mp h).2
  refine le_trans (b := ticket b T I (M.filter p)) ?_
    (Finset.single_le_sum (f := fun I => ticket b T I (M.filter p)) (fun _ _ => zero_le _)
      (take_all S T M))
  rw [ticket,ind_t q,one_mul,← pack_add t,Multiset.filter_add_not,prize_eq]


#print axioms prizes_of
#print axioms prizes_mm
end FH.Short17
