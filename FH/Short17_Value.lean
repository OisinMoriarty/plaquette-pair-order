/-
FH.Short17_Value. Expand the product to charge every possible set of selected blocks.
-/
import FH.Short17_Witness
import FH.DT_Hot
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

def value (b : ℕ) (S : Finset Cell) (T r : ℝ) (M : Multiset Ev) :=
  prizes b S T M * er ((r)^M.card)

lemma sumW_value (Q : Box) (S : Finset Cell) (T r : ℝ) :
    Ins.sumW Q r (pay b S T) ≤ J Q.t0 Q.t1 (value b S T r) := by
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [mul_comm, mul_assoc,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_of_le_one_left (zero_le _) (FH.HX.Sh.ind_le _)).trans ?_
  refine le_of_eq (lintegral_congr fun ts => ?_)
  rw [value,card_ms]; rfl

lemma value_bound (Q : Box) (S : Finset Cell) (T : ℝ) (hr : 0 ≤ r) : J Q.t0 Q.t1 (value b S T r) = ∏ z ∈ S, (oneCell b Q r (prize T) z + 1) := by
  let G := fun I M => ticket b T I M * er ((r)^M.card)
  have t (I) : MM (G I) :=
    fun n e => (ticket_mm (b:=b) T I n e).mul (card_mm (fun j => er ((r)^j)) n e)
  have e (M : Multiset Ev) : value b S T r M = ∑ I ∈ S.powerset, G I M := by
    rw [value,prizes,Finset.sum_mul]
  rw [show value b S T r = _ from funext e, DT.Charge.J_sum _ t,
    Finset.prod_add (oneCell b Q r (prize T)) (fun _ => 1)]
  simp only [Finset.prod_const_one,mul_one]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← packed_J (b:=b) Q hr]
  exact FH.HX.Sh.J_congr fun M => mul_assoc _ _ _


#print axioms sumW_value
#print axioms value_bound
end FH.Short17
