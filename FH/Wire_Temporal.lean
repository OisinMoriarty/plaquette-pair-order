/-
The right-continuous failure process accumulates exactly the jumps up
to and including a time. The resulting slab identity uses (j,j+1].
-/
import FH.Wire_Event
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

theorem telescope {A : Type*} [AddCommGroup A] (F : ℕ → A) (n : ℕ) :
    (∑ j : Fin n, (F (j.val + 1) - F j.val)) = F n - F 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1) - F j) n,Finset.sum_range_sub]

theorem through {n m : ℕ} (F : ℕ → Qty) (h : m ≤ n) :
    (∑ j : Fin n, if j.val < m then (F (j.val + 1) - F j.val) else 0) = F m - F 0 := by
  have he := telescope (fun i => F (min i m)) n
  rw [min_eq_right h,Nat.zero_min] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [min_eq_left hi,min_eq_left hi.le]
  · rw [min_eq_right (by omega),min_eq_right (by omega),sub_self]

namespace Batch
variable (B : Batch b ε hor d J)

def held (x : Sl d) (t : ℝ) := excess b (stt (Y:=Ysy b ε hor d) B.ω t x)
def seq (x : Sl d) (n : ℕ) := excess b (stk (Y:=Ysy b ε hor d) B.ω.1.2.1 B.ω.1.2.2 n x)

omit [NeZero J] in
theorem seam (x : Sl d) : B.held x J = B.held x 0 := by
  have h₀ : Nt B.ω.2 0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
    fun k _ => not_le.mpr (B.t k).2.1)
  have h₁ : Nt B.ω.2 J = B.ω.1.1 := by
    unfold Nt
    rw [Finset.filter_true_of_mem (fun k _ => (B.t k).2.2.le),Finset.card_univ,Fintype.card_fin]
  have hs := B.cfg.1.seam
  rw [if_pos rfl] at hs
  unfold held stt
  rw [h₀,h₁,hs];rfl

omit [NeZero J] in
theorem delta (x : Sl d) (k : B.I) :
    B.seq x (k.val+1) - B.seq x k.val = B.gap k x := by
  unfold seq
  simp only [stk,dif_pos k.isLt]
  split_ifs with h
  · rw [B.cfg.1.inp k x h]
  · rw [sub_self,B.off k x h]

omit [NeZero J] in
theorem through_time (x : Sl d) (t : ℝ) :
    (∑ k, if B.ω.2 k ≤ t then B.gap k x else 0) = B.held x t - B.seq x 0 := by
  have h : Nt B.ω.2 t ≤ B.ω.1.1 :=
    (Finset.card_le_univ _).trans (Fintype.card_fin _).le
  refine Eq.trans ?_ (through (B.seq x) h)
  exact Finset.sum_congr rfl fun k _ => by simp only [lt_Nt B.cfg.2.1.2,B.delta]

omit [NeZero J] in
theorem increment (x : Sl d) (j : ℕ) :
    B.held x (j+1) - B.held x j =
      ∑ k, if (j:ℝ) < B.ω.2 k ∧ B.ω.2 k ≤ j+1 then B.gap k x else 0 := by
  rw [← sub_sub_sub_cancel_right (B.held x (j+1)) (B.held x j) (B.seq x 0),
    ← B.through_time,← B.through_time,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : B.ω.2 k ≤ j
  · have h' : B.ω.2 k ≤ j+1 := by linarith
    simp [h,h',not_lt.mpr h]
  · simp [h,lt_of_not_ge h]
end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.increment

