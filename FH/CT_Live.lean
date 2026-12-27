import FH.CT_Room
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


lemma stk_out (n : ℕ) {x : Sl d} (hx : x ∉ a.xy.fr.X) :
    stk ω.1.2.1 ω.1.2.2 n x = none := by
  induction n with
  | zero => exact h.base _
  | succ n ih =>
    rw [stk]; dsimp only
    split
    next hi => rw [if_neg (fun e => hx ((h.spot ⟨n,hi⟩).1 e)),ih]
    next => exact ih

lemma live {u : ℝ} {x : Sl d} (hu : stt ω u x ≠ none) :
    0 < u ∧ u < J ∧ x ∈ a.xy.fr.X ∧ tj J ⌊u⌋ ∈ a.clk.X := by
  have p : 0 < u := by
    by_contra! h0
    have e : Nt ω.2 u = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.2 fun i _ =>
      (h0.trans_lt (h.s.1 i).1).not_ge)
    exact hu (by rw [stt,e,stk]; exact h.base _)
  have q : u < J := by
    by_contra! hJ
    have e : Nt ω.2 u = ω.1.1 := by
      unfold Nt
      rw [Finset.filter_true_of_mem (fun i _ => ((h.s.1 i).2.trans_le hJ).le),Finset.card_univ,Fintype.card_fin]
    have g := h.v.seam
    rw [if_pos rfl] at g
    exact hu (by rw [stt,e,g]; exact h.base _)
  exact ⟨p,q,a.mem.1 (h.f (foot_of b ε hor p.le q hu))⟩

end Room
end Gate

#print axioms Gate.Room.live
end FH.CT
