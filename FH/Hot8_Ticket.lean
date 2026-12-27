/-
FH.Hot8_Ticket. Exponential moment controlled by the chosen subset of all crowded cells. No seam events are added.
-/
import FH.Hot8_CellTail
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
def cost (S : Finset Cell) (T : ℝ) (M : Multiset Ev) : ℝ :=
  ∑ z ∈ S, bill T (nocc z M)

def ticket (T : ℝ) (I : Finset Cell) (M : Multiset Ev) :=
  HX.Sh.ind (∀ x ∈ M, sel I x.1 x.2) * pack I (prize T) M

def prizes (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :=
  ∑ I ∈ S.powerset, ticket T I M

lemma ticket_mm (T : ℝ) (I : Finset Cell) : MM (ticket T I) :=
  MM.indmul (pack_mm I (prize T)) (sel_meas I)

lemma prizes_mm (S : Finset Cell) (T : ℝ) : MM (prizes S T) :=
  fun n e => Finset.measurable_sum _ (fun I _ => ticket_mm T I n e)

def chosen (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :=
  S.filter fun z => T < (nocc z M:ℝ)

lemma take_all (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    chosen S T M ∈ S.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)

lemma prize_eq (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    er (Real.exp (cost S T M/4)) = pack (chosen S T M) (prize T) M := by
  have e : ∑ z ∈ chosen S T M, bill T (nocc z M) = cost S T M :=
    Finset.sum_filter_of_ne fun z _ h => by by_contra k;exact h (if_neg k)
  rw [← e,Finset.sum_div,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun z hz => (if_pos (Finset.mem_filter.mp hz).2).symm

lemma prizes_of (S : Finset Cell) (T : ℝ) (M : Multiset Ev) :
    er (Real.exp (cost S T M/4)) ≤
      prizes S T (M.filter fun x => sel (chosen S T M) x.1 x.2) := by
  let I := chosen S T M
  let p := fun x : Ev => sel I x.1 x.2
  have q : ∀ x ∈ M.filter p, sel I x.1 x.2 := fun _ h => (Multiset.mem_filter.mp h).2
  have t : ∀ x ∈ M.filter (fun x => ¬ p x), ¬sel I x.1 x.2 :=
    fun _ h => (Multiset.mem_filter.mp h).2
  refine le_trans (b := ticket T I (M.filter p)) ?_
    (Finset.single_le_sum (f := fun I => ticket T I (M.filter p)) (fun _ _ => zero_le _)
      (take_all S T M))
  rw [ticket,ind_t q,one_mul,← pack_add t,Multiset.filter_add_not,prize_eq]


#print axioms prizes_of
#print axioms prizes_mm
end FH.Hot8
