/-
TT: copy of FH.CY_HStack with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
The stack around the time circle, split into the two runs before and after the new cut.
-/
import FH.TT_HMove
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

def heldAt (a : Board d) (j : Fin (n+1)) (v : Fin n → (Ysy b ε hor d).V)
    (η : Sl d → Option b.Λ) (k : ℕ) : Sl d → Option b.Λ :=
  stk (a.letters j v) (relocate a.site (stk v η j)) k

theorem carry_step (hD : D.Good) (a : Board d) (j : Fin (n+1)) (i : Fin n)
    (hx : heldAt a j v η (advance j i) (a.site x) = stk v η i x) :
    heldAt a j v η ((advance j i).val+1) (a.site x) = stk v η (i.val+1) x := by
  unfold heldAt at *
  simp only [stk,dif_pos i.isLt,dif_pos (advance j i).isLt,Fin.eta,Board.letter_at,
    Board.hits a hD,hx]
  by_cases h : x ∈ 𝐘.X (v i).1
  · rw [if_pos h,if_pos h]
    exact congrArg (mask (Y:=Ysy b ε hor d)) (relocate_at a.site (v i).2.2 x)
  rw [if_neg h,if_neg h]

theorem carry_right (hD : D.Good) (a : Board d) (j : Fin (n+1))
    (v : Fin n → (Ysy b ε hor d).V) (η : Sl d → Option b.Λ) (x : Sl d)
    (k : ℕ) (hk : k ≤ (other j).val) :
    heldAt a j v η k (a.site x) = stk v η (k+j.val) x := by
  have := partition_at j
  induction k with
  | zero =>
    rw [zero_add,heldAt,stk,relocate_at]
  | succ k ih =>
    let i : Fin n := ⟨k+j.val,by omega⟩
    have h₁ : (advance j i).val = k := by rw [advance_val];dsimp [i];split <;> omega
    have h₂ : heldAt a j v η (advance j i) (a.site x) = stk v η i x := by
      rw [h₁];exact ih (by omega)
    rw [show k+1+j.val=i.val+1 by dsimp [i];omega,← h₁]
    exact carry_step hD a j i h₂

theorem carry_left (hD : D.Good) (a : Board d) (j : Fin (n+1))
    (h : stk v η n = η) (x : Sl d) (k : ℕ) (hk : k ≤ j.val) :
    heldAt a j v η (k+(other j).val) (a.site x) = stk v η k x := by
  have p := partition_at j
  induction k with
  | zero =>
    rw [zero_add,carry_right hD a j v η x _ le_rfl,add_comm,p,h,stk]
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have h₁ : (advance j i).val = k+(other j).val := by rw [advance_val];dsimp [i];split <;> omega
    have h₂ : heldAt a j v η (advance j i) (a.site x) = stk v η i x := by
      rw [h₁];exact ih (by omega)
    rw [show k+1+(other j).val = (advance j i).val+1 by omega]
    exact carry_step hD a j i h₂

#print axioms carry_right
#print axioms carry_left
end FH.CY.GT
