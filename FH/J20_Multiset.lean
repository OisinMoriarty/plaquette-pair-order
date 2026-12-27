/- Use the insertion estimate for a sum of product observables. -/
import FH.J20_Rich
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


def pay (P : Params) (m : ℕ) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  prizes P m (ms ts ev)

lemma witness (P : Params) (m : ℕ) (Q : Box) :
    Witness Q (fun ℓ => er (Real.exp (price P m ℓ/4))) (pay P m) := by
  intro ℓ s _
  let L := ℓ.filter fun x => sel m (chosen P m ℓ) x.1 x.2
  have d : L.Sublist ℓ := List.filter_sublist
  obtain ⟨n,t,e,u,p⟩ := srt_get L (s.sublist d)
  refine ⟨n,t,e,u,by rw [p] at d;exact d,?_⟩
  unfold pay
  rw [ms_list,← p]
  have q := prizes_of P m ℓ
  rw [Multiset.filter_coe] at q
  exact q

def value (P : Params) (m : ℕ) (M : Multiset Ev) :=
  prizes P m M * er ((DT.Charge.rate P m)^M.card)

lemma bill_value (P : Params) (m : ℕ) :
    bill m (DT.Charge.rate P m) (pay P m) ≤ J 0 m (value P m) := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [mul_comm, mul_assoc,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_of_le_one_left (zero_le _) (FH.HX.Sh.ind_le _)).trans ?_
  refine le_of_eq (lintegral_congr fun ts => ?_)
  rw [value,card_ms]; rfl

lemma value_bound (P : Params) (m : ℕ) : J 0 m (value P m) ≤ gen P m := by
  let G := fun I M => ticket P m I M * er ((DT.Charge.rate P m)^M.card)
  have t (I) : MM (G I) :=
    fun n e => (ticket_mm P m I n e).mul (card_mm (fun j => er ((DT.Charge.rate P m)^j)) n e)
  have e (M : Multiset Ev) : value P m M = ∑ I ∈ family m, G I M := by
    rw [value,prizes,Finset.sum_mul]
  rw [show value P m = _ from funext e, J_sum _ t]
  refine le_trans ?_ (family_sum m (oneCell P m (prize P m)))
  refine Finset.sum_le_sum fun I _ => le_of_eq ?_
  rw [← packed_J]
  exact FH.HX.Sh.J_congr fun M => mul_assoc _ _ _

end FH.J20
#print axioms FH.J20.value_bound
