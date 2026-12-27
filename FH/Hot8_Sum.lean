/-
FH.Hot8_Sum. The countable crowding statistic is a real finite sum. The identity holds even before imposing the history constraints.
-/
import FH.Hot8_Ticket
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

def total (T : ℝ) (fl : FreeList) : ℝ := ∑' z : Cell, bill T (nCell fl z)

def support (fl : FreeList) : Finset Cell :=
  Finset.univ.image fun i => (((moveOrigin (fl.2.2 i)).getD ((0,0),(0,0))).1,⌊fl.2.1 i⌋)

theorem bill_zero (T : ℝ) : bill T 0 = 0 := by simp [bill]
theorem bill_nn (T : ℝ) (k : ℕ) : 0 ≤ bill T k := by
  unfold bill
  exact ite_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) le_rfl

theorem some_cell {fl : FreeList} (h : nCell fl z ≠ 0) :
    ∃ i, cls z (fl.2.1 i) (fl.2.2 i) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem outside (fl : FreeList) (h : z ∉ support fl) : nCell fl z = 0 := by
  by_contra a
  obtain ⟨i,y,g,f⟩ := some_cell a
  exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [g,f];rfl⟩)

theorem total_er (T : ℝ) (fl : FreeList) :
    er (total T fl) = ∑' z : Cell, if T < nCell fl z then
      er (nCell fl z * Real.log (nCell fl z)) else 0 := by
  rw [total,tsum_eq_sum (s := support fl) (fun z h => by rw [outside fl h,bill_zero]),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => bill_nn _ _),
    tsum_eq_sum (s := support fl) (fun z h => by simp [outside fl h])]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold bill
  split_ifs <;> simp

theorem total_box (T : ℝ) (q : ts ∈ simplex Q n) (a : ∀ i, (ev i).ok Q.sites) :
    total T ⟨n,ts,ev⟩ = cost (BR.cellsOf Q) T (ms ts ev) := by
  have e : ∀ z ∉ BR.cellsOf Q, nCell ⟨n,ts,ev⟩ z = 0 := by
    intro z hz
    by_contra k
    obtain ⟨i,v⟩ := some_cell k
    exact hz (inside v (a i) (q.2 i).1 (q.2 i).2)
  rw [total,tsum_eq_sum (s := BR.cellsOf Q) (fun z h => by rw [e z h,bill_zero]),cost]
  exact Finset.sum_congr rfl fun z _ => by rw [count]
#print axioms total_er
#print axioms total_box
end FH.Hot8
