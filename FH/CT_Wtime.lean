import FH.CT_Seen
import FH.CT_Scale
import FH.CT_Live
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.AR FH.PB FH.R6

namespace Gate

variable {b : SBas D} {ε : ℝ} {hor : Bool}
    {P : Params} {κ g : ℝ}
local notation "Y₁" => Ysy b ε hor d
local notation "Y₂" => Ysy b ε hor e

variable {a : Gate d J e K} {ω : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}

namespace Room
variable (h : Room a b ε hor ω)
include h

open Tags

lemma clock_at {j : Fin J} {χ : Bool} {x : Sl d} (u : stt ω (level j χ) x ≠ none) :
    ∃ i ∈ a.clk.X, i.val = j.val + (if χ then 0 else 1) ∧ level j χ = (i.val:ℝ) := by
  have h' := h.live u
  cases χ with
  | true =>
    have e : level j true = (j.val:ℝ) := rfl
    obtain ⟨_,_,_,ht⟩ := h'
    rw [e,Int.floor_natCast,tj_plain] at ht
    exact ⟨j,ht,by simp,e⟩
  | false =>
    have hj : j.val + 1 < J := by
      by_contra! g
      have e : j.val+1 = J := by omega
      have k := h'.1
      simp [level,e] at k
    let i : Fin J := ⟨_,hj⟩
    have e : level j false = (i.val:ℝ) := by simp [level,i,Nat.mod_eq_of_lt hj]
    obtain ⟨_,_,_,ht⟩ := h'
    rw [e,Int.floor_natCast,tj_plain] at ht
    exact ⟨i,ht,rfl,e⟩

lemma clock_push (s : a.Spare) {j : Fin J} {χ : Bool} {x : Sl d}
    (u : stt ω (level j χ) x ≠ none) :
    1 ≤ j.val ∧ ((a.clk.u j).val : ℤ) = j.val + a.k ∧
    level (a.clk.u j) χ = level j χ + a.k := by
  obtain ⟨i,hi,e₁,e₂⟩ := h.clock_at u
  have e₃ := a.time i hi
  have p := s.low i hi
  have q := s.low' _ (a.clk.forth _ hi)
  have l := (a.int' _ (a.clk.forth _ hi)).2
  have v : ((a.clk.u j).val:ℤ) = j.val + a.k := by
    rw [s.up]
    apply tj_exact <;> split at e₁ <;> omega
  refine ⟨by split at e₁ <;> omega,v,?_⟩
  rw [e₂]
  have e₄ : ((a.clk.u j).val : ℝ) = j.val + (a.k : ℝ) := by exact_mod_cast v
  cases χ with
  | true => simp [level,e₄, e₁]
  | false =>
    have hu : (a.clk.u j).val+1 < K := by omega
    simp [level,Nat.mod_eq_of_lt hu,e₄,e₁]
    ring

end Room
end Gate

#print axioms Gate.Room.clock_push
end FH.CT
