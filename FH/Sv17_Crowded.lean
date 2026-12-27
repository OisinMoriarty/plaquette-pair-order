/-
FH.Sv17_Crowded. Count the moves above cutoff by summing the prices of origin cells. The origin is the losing end, regardless of orientation.
-/
import FH.Sv17_Moment
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

def cell (fl : FreeList) (i : Fin fl.1) : Cell :=
  (((moveOrigin (fl.2.2 i)).getD ((0,0),(0,0))).1,⌊fl.2.1 i⌋)

def move (fl : FreeList) (i : Fin fl.1) := (fl.2.2 i).isPin = false

def hot (D : ℝ) (fl : FreeList) (i : Fin fl.1) : Prop :=
  move fl i ∧ D < nCell fl (cell fl i)

def extra (D : ℝ) (fl : FreeList) (i : Fin fl.1) : ℝ := if hot D fl i then 1 else 0

theorem extra_nn (D : ℝ) (fl : FreeList) (i : Fin fl.1) : 0 ≤ extra D fl i := by
  unfold extra;split <;> norm_num

theorem cls_iff (fl : FreeList) (i : Fin fl.1) (z : Cell) :
    Hot8.cls z (fl.2.1 i) (fl.2.2 i) ↔ move fl i ∧ cell fl i = z := by
  obtain ⟨x,t⟩ := z
  unfold cell move Hot8.cls
  cases h : fl.2.2 i with
  | pin => simp [FreeEvent.isPin,moveOrigin]
  | move x hor a b a' b' =>
    by_cases g : a'.n < a.n <;> simp [FreeEvent.isPin,moveOrigin,g]

theorem cells (fl : FreeList) (z : Cell) :
    (∑ i, if move fl i ∧ cell fl i = z then (1:ℝ) else 0) = nCell fl z := by
  simp only [← cls_iff,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem sum_extra (h : Real.exp 1 ≤ D) (fl : FreeList) :
    (∑ i, extra D fl i) ≤ Hot8.total D fl := by
  let s := Hot8.support fl
  have mem (i : Fin fl.1) : cell fl i ∈ s :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let f := fun z i => if move fl i ∧ cell fl i = z then (1:ℝ) else 0
  have point (i : Fin fl.1) :
      extra D fl i = ∑ z ∈ s, if D < nCell fl z then f z i else 0 := by
    rw [Finset.sum_eq_single_of_mem (cell fl i) (mem i)]
    · unfold extra hot f
      by_cases t : D < nCell fl (cell fl i) <;> simp [t]
    · intro z _ e
      simp [f,Ne.symm e]
  rw [Finset.sum_congr rfl (fun i _ => point i),Finset.sum_comm,Hot8.total,
    tsum_eq_sum (s:=s) (fun z hz => by rw [Hot8.outside fl hz,Hot8.bill_zero])]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold Hot8.bill
  by_cases q : D < nCell fl z
  · simp only [if_pos q]
    rw [show ∑ i, f z i = (nCell fl z:ℝ) from cells fl z]
    exact le_mul_of_one_le_right (by positivity) ((Real.le_log_iff_exp_le
      ((Real.exp_pos _).trans_le (h.trans q.le))).mpr (h.trans q.le))
  simp [q]

#print axioms sum_extra
end FH.Sv17
