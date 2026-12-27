/-
FH.Sv17_Cold. At most 24 times width squared times cutoff cold incidences. All excess is covered by the small record.
-/
import FH.Sv17_Size
import FH.Sv17_Support
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

def share (D : ℝ) (fl : FreeList) (z : Cell) (i : Fin fl.1) : ℝ :=
  if (nCell fl z:ℝ) ≤ D then (if move fl i ∧ cell fl i = z then 1 else 0) else 0

theorem share_nn (D : ℝ) (fl : FreeList) (z : Cell) (i : Fin fl.1) :
    0 ≤ share D fl z i := by
  unfold share;split_ifs <;> norm_num

theorem pay (hd : 0 ≤ D) (fl : FreeList) (z : Cell) : ∑ i, share D fl z i ≤ D := by
  unfold share
  by_cases h : (nCell fl z:ℝ) ≤ D
  · simp only [if_pos h,cells]
    exact h
  simpa [h] using hd

theorem cover_i {S : Finset Site} (hf : ∀ i, (fl.2.2 i).ok S) (i : Fin fl.1) :
    cold D R T fl i ≤ ∑ z ∈ strip R T, share D fl z i := by
  have nn := Finset.sum_nonneg (s:=strip R T)
    (fun z _ => share_nn D fl z i)
  unfold cold
  split
  · exact nn
  rename_i h
  by_cases p : 0 < ((piece R fl i).filter (inc R T)).length
  · obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp p
    obtain ⟨m,w⟩ := List.mem_filter.mp ha
    obtain ⟨mv,g⟩ := in_strip hf i m w
    have t : (nCell fl (cell fl i):ℝ) ≤ D := le_of_not_gt fun j => h ⟨mv,j⟩
    have v := congrArg List.length (half_times R (fl.2.1 i) (fl.2.2 i))
    rw [List.length_map] at v
    refine le_trans ?_ (Finset.single_le_sum (f:=fun z => share D fl z i)
      (fun z _ => share_nn D fl z i) g)
    simp [share,t,mv]
    have b : ((piece R fl i).filter (inc R T)).length ≤ 1 :=
      (List.length_filter_le ..).trans (by unfold piece;rw [v];split <;> simp)
    exact_mod_cast b
  simpa [Nat.eq_zero_of_not_pos p] using nn

theorem cold_le {S : Finset Site} (hf : ∀ i, (fl.2.2 i).ok S)
    (hd : 0 ≤ D) (ht : 256 ≤ T.width R) (hk : T.k1 < 2 ^ T.j) (hc : R.IsCube) :
    ∑ i, cold D R T fl i ≤ 24 * D * T.width R ^ 2 := by
  refine (Finset.sum_le_sum (fun i _ => cover_i (D:=D) (R:=R) (T:=T) hf i)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun z _ => pay hd fl z)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (strip_card ht hk hc) hd).trans_eq (by ring)

theorem excess {S : Finset Site} (h : MHist) (hf : ∀ i, (h.fl.2.2 i).ok S)
    (hd : 0 ≤ D) (ht : 256 ≤ T.width R) (hk : T.k1 < 2 ^ T.j) (hc : R.IsCube)
    {A : ℝ} (ha : 24*D ≤ A) :
    max 0 ((KP R (candRec rk h R) T : ℝ) - A * T.width R ^ 2) ≤
      KP R (scarce D rk h R) T := by
  rw [split_KP D]
  refine max_le (Nat.cast_nonneg _) ?_
  have e := (cold_le hf hd ht hk hc).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  linarith only [e]

#print axioms excess
end FH.Sv17
