/-
The exact station cancellation, with both choices of vertical read time.
The telescope includes the terminal-to-initial seam equation.
-/
import FH.Wire_Anchor
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
namespace Batch
variable (B : Batch b ε hor d J)
variable {x : Sl d} {j : Fin J}

def slab (x : Sl d) (j : Fin J) :=
  atV (.ps x (afterLevel B.χ j) : MkB d J) (B.held x ((j:ℕ)+1) - B.held x (j:ℕ))

def vertical (x : Sl d) (j : Fin J) :=
  let p := excess b (B.read x j)
  atV (.ps x (tj J ((j:ℕ)+1)) : MkB d J) p - atV (.ps x j) p

def pole (x : Sl d) (n : ℕ) :=
  atV (.ps x (tj J n) : MkB d J) (B.held x n)

theorem slabs (h : B.Regular) (x : Sl d) :
    (∑ k, atV (.ps x (B.lev k) : MkB d J) (B.gap k x)) = ∑ j, B.slab x j := by
  simp only [slab,B.increment,map_sum]
  rw [Finset.sum_comm (s:= (Finset.univ : Finset (Fin J)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨j,hj,huniq⟩ := slot_unique (B.t k)
  rw [Finset.sum_eq_single j]
  · rw [if_pos (show (j:ℕ) < B.ω.2 k ∧ B.ω.2 k ≤ (j:ℕ)+1 from hj)]
    exact B.level_eq h k x hj
  · intro i _ hi
    rw [if_neg (fun he : (i:ℕ) < B.ω.2 k ∧ B.ω.2 k ≤ (i:ℕ)+1 => hi (huniq i he)),map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

omit [NeZero J] in
theorem read_eq (x : Sl d) (j : Fin J) :
    excess b (B.read x j) = if B.χ then B.held x (j:ℕ) else B.held x ((j:ℕ)+1) := by
  unfold read rdt
  split_ifs
  · rfl
  · by_cases h : j.val + 1 < J
    · rw [Nat.mod_eq_of_lt h]
      push_cast
      rfl
    · have he : j.val+1 = J := by omega
      rw [he,Nat.mod_self,Nat.cast_zero]
      rw [show (j.val:ℝ)+1 = J by exact_mod_cast he]
      exact (B.seam x).symm

theorem cancel (x : Sl d) (j : Fin J) :
    B.slab x j + B.vertical x j = B.pole x (j.val+1) - B.pole x j.val := by
  simp only [slab,vertical,pole,B.read_eq,afterLevel,tj_id,Nat.cast_add,Nat.cast_one,map_sub]
  split_ifs <;> abel

theorem total_zero (h : B.Regular) :
    (∑ k, B.jump k) + (∑ x : Sl d, ∑ j, B.vertical x j) = 0 := by
  unfold jump
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [B.slabs h,← Finset.sum_add_distrib]
  simp only [B.cancel,telescope]
  have he : tj J J = tj J 0 := by
    apply Fin.ext
    change ((J:ℤ)%J).toNat = ((0:ℤ)%J).toNat
    simp
  simp [pole,he,B.seam]
end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.total_zero

