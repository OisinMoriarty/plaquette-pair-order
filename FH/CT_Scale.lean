import FH.CT_Port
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

open Tags

/-- Global clock reduction by the specified integer shift, with spare levels on
both sides of the site window. -/
structure Spare (a : Gate d J e K) : Prop where
  up : ∀ j, a.clk.u j = tj K ((j.val:ℤ)+a.k)
  dn : ∀ j, a.clk.v j = tj J ((j.val:ℤ)-a.k)
  low : ∀ j ∈ a.clk.X, 2 ≤ j.val
  low' : ∀ j ∈ a.clk.Y, 2 ≤ j.val

lemma Spare.rev (h : a.Spare) : a.rev.Spare :=
  ⟨fun j => by simpa only [Gate.rev,Frame.rev,sub_eq_add_neg] using h.dn j,
   fun j => by simpa only [Gate.rev,Frame.rev,sub_neg_eq_add] using h.up j,h.low',h.low⟩

lemma tj_exact {l : ℤ} (h : 0 ≤ l) (g : l < J) : ((tj J l).val:ℤ) = l :=
  (congrArg (fun n : ℤ => (n.toNat:ℤ)) (Int.emod_eq_of_lt h g)).trans (Int.toNat_of_nonneg h)

lemma Spare.fwd (h : a.Spare) {l : ℤ} (h₀ : 0 ≤ l) (hJ : l < J) :
    a.clk.u (tj J l) = tj K (l+a.k) := by
  rw [h.up,tj_exact h₀ hJ]

lemma Spare.st (h : a.Spare) (x : Pl d) {l : ℤ} (h₀ : 1 ≤ l) (hJ : l ≤ J) :
    a.phi (station x l) = station (a.xy.fr.u x) (l+a.k) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change a.clk.u (tj J (l-1)) = tj K (l+a.k-1)
  rw [h.fwd (by omega) (by omega),show l-1+a.k = l+a.k-1 by omega]

lemma Spare.point (h : a.Spare) (x : Pl d) {t : ℝ} (ht : 1 ≤ ⌊t⌋) (ht' : ⌊t⌋ < J) :
    a.phi (cellR (x,t)) = cellR (a.xy.fr.u x,t+a.k) := by
  simp only [cellR,Int.fract_add_intCast,Int.floor_add_intCast]
  split
  · exact h.st x ht (by omega)
  · exact Prod.ext (Prod.ext rfl (h.fwd (by omega) ht')) rfl

lemma lvl_slide (χ : Bool) (t : ℝ) (k : ℤ) : lvl χ (t+k) = lvl χ t + k := by
  cases χ <;> simp [lvl,Int.floor_add_intCast,Int.ceil_add_intCast]

lemma lvl_band (χ : Bool) (t : ℝ) : ⌊t⌋ ≤ lvl χ t ∧ lvl χ t ≤ ⌊t⌋+1 := by
  cases χ with
  | false => simp [lvl]
  | true =>
    simp only [lvl,if_true]
    exact ⟨Int.floor_le_ceil _,Int.ceil_le.mpr (by push_cast; exact (Int.lt_floor_add_one t).le)⟩

end Gate

#print axioms Gate.Spare.point
end FH.CT
