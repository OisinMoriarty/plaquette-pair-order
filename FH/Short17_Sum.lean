/-
FH.Short17_Sum. The bill is supported on the finitely many occupied classes.
-/
import FH.Short17_Ticket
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

def total (b : ℕ) (T : ℝ) (fl : FreeList) : ℝ := ∑' z : Cell, Hot8.bill T (count b fl z)

def support (b : ℕ) (fl : FreeList) : Finset Cell :=
  Finset.univ.image fun i => block b (anchor (fl.2.2 i)) (fl.2.1 i)

theorem some_cell {fl : FreeList} (h : count b fl z ≠ 0) :
    ∃ i, cls b z (fl.2.1 i) (fl.2.2 i) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem outside (fl : FreeList) (h : z ∉ support b fl) : count b fl z = 0 := by
  by_contra a
  obtain ⟨i,_,g⟩ := some_cell a
  exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,g⟩)

theorem total_er (b : ℕ) (T : ℝ) (fl : FreeList) :
    er (total b T fl) = ∑' z : Cell, if T < count b fl z then
      er (count b fl z * Real.log (count b fl z)) else 0 := by
  rw [total,tsum_eq_sum (s := support b fl) (fun z h => by rw [outside fl h,bill_zero]),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => bill_nn _ _),
    tsum_eq_sum (s := support b fl) (fun z h => by simp [outside fl h])]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Hot8.bill
  split_ifs <;> simp

theorem total_box (T : ℝ) (q : ts ∈ simplex Q n) (a : ∀ i, (ev i).ok Q.sites) :
    total b T ⟨n,ts,ev⟩ = cost b (labels b Q) T (ms ts ev) := by
  have e : ∀ z ∉ labels b Q, count b ⟨n,ts,ev⟩ z = 0 := by
    intro z hz
    by_contra k
    obtain ⟨i,v⟩ := some_cell k
    exact hz (inside v (a i) (q.2 i).1 (q.2 i).2)
  rw [total,tsum_eq_sum (s := labels b Q) (fun z h => by rw [e z h,bill_zero]),cost]
  exact Finset.sum_congr rfl fun z _ => by rw [count_ms]
#print axioms total_er
#print axioms total_box
end FH.Short17
