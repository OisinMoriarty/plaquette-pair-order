/- Select all moves in crowded cells in the open ensemble.
   Keeping the seam classes allows reuse of the torus cell bound. -/
import FH.J18_Gap
import FH.DT_GenBd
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


def price (P : Params) (m : ℕ) (M : Multiset Ev) : ℝ :=
  ∑ z ∈ cells m, DT.Charge.fee P m (nocc m z M)

def ticket (P : Params) (m : ℕ) (I : Finset CellT) (M : Multiset Ev) :=
  HX.Sh.ind (∀ x ∈ M, sel m I x.1 x.2) * pack m I (prize P m) M

def prizes (P : Params) (m : ℕ) (M : Multiset Ev) :=
  ∑ I ∈ family m, ticket P m I M

lemma ticket_mm (P : Params) (m : ℕ) (I : Finset CellT) : MM (ticket P m I) :=
  MM.indmul (pack_mm m I (prize P m)) (sel_meas m I)

lemma prizes_mm (P : Params) (m : ℕ) : MM (prizes P m) :=
  fun n e => Finset.measurable_sum _ (fun I _ => ticket_mm P m I n e)

def chosen (P : Params) (m : ℕ) (M : Multiset Ev) :=
  (cells m).filter fun z => DT.Charge.seam m z ∨ threshold P m < (nocc m z M:ℝ)

lemma take_all (P : Params) (m : ℕ) (M : Multiset Ev) :
    chosen P m M ∈ family m := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
        fun _ hz hs => Finset.mem_filter.2 ⟨hz,Or.inl hs⟩⟩

lemma prize_eq (P : Params) (m : ℕ) (M : Multiset Ev) :
    er (Real.exp (price P m M/4)) = pack m (chosen P m M) (prize P m) M := by
  have e : ∑ z ∈ chosen P m M, DT.Charge.fee P m (nocc m z M) = price P m M :=
    Finset.sum_filter_of_ne fun z _ h => Or.inr (by by_contra k;exact h (if_neg k))
  rw [← e,Finset.sum_div,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  exact Finset.prod_congr rfl fun z hz => (if_pos (Finset.mem_filter.mp hz).2).symm

lemma prizes_of (P : Params) (m : ℕ) (M : Multiset Ev) :
    er (Real.exp (price P m M/4)) ≤
      prizes P m (M.filter fun x => sel m (chosen P m M) x.1 x.2) := by
  let I := chosen P m M
  let p := fun x : Ev => sel m I x.1 x.2
  have q : ∀ x ∈ M.filter p, sel m I x.1 x.2 := fun _ h => (Multiset.mem_filter.mp h).2
  have t : ∀ x ∈ M.filter (fun x => ¬ p x), ¬sel m I x.1 x.2 :=
    fun _ h => (Multiset.mem_filter.mp h).2
  refine le_trans (b := ticket P m I (M.filter p)) ?_
    (Finset.single_le_sum (f := fun I => ticket P m I (M.filter p)) (fun _ _ => zero_le _)
      (take_all P m M))
  rw [ticket,ind_t q,one_mul,← pack_add t,Multiset.filter_add_not,prize_eq]

end FH.J20
#print axioms FH.J20.prizes_of
