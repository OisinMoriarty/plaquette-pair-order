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

lemma XA (i : Fin ω.1.1) : (Y₂).X ((a.move b ε hor ω).1.2.1 i).1 =
    ((Y₁).X (ω.1.2.1 i).1).image a.xy.fr.u :=
  a.xy.support h.hd a.sorted (h.spot i).1

lemma member (i : Fin ω.1.1) {x : Sl d} (hx : x ∈ a.xy.fr.X) :
    a.xy.fr.u x ∈ (Y₂).X ((a.move b ε hor ω).1.2.1 i).1 ↔ x ∈ (Y₁).X (ω.1.2.1 i).1 := by
  rw [h.XA i]
  constructor
  · intro e
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.1 e
    exact a.xy.fr.inj ((h.spot i).1 hy) hx hxy ▸ hy
  · exact Finset.mem_image_of_mem _

lemma untouched (i : Fin ω.1.1) {y : Sl e} (hy : y ∉ a.xy.fr.Y) :
    y ∉ (Y₂).X ((a.move b ε hor ω).1.2.1 i).1 := by
  rw [h.XA i]
  intro e
  exact hy (Finset.image_subset_iff.mpr (fun x hx => a.xy.fr.forth _ ((h.spot i).1 hx)) e)

lemma stack (n : ℕ) :
    stk (a.move b ε hor ω).1.2.1 (a.move b ε hor ω).1.2.2 n =
    a.xy.fr.push none (stk (Y:=Y₁) ω.1.2.1 ω.1.2.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stk,stk]
    funext y
    dsimp only
    split
    next hi =>
      change n < ω.1.1 at hi
      let i : Fin ω.1.1 := ⟨n,hi⟩
      by_cases hy : y ∈ a.xy.fr.Y
      · obtain ⟨x,hx,rfl⟩ : ∃ x ∈ a.xy.fr.X, a.xy.fr.u x = y :=
          ⟨_,a.xy.fr.back _ hy,a.xy.fr.uv _ hy⟩
        rw [Frame.push_on _ _ hx, ih, Frame.push_on _ _ hx]
        rw [dif_pos hi]
        have m := h.member i hx
        split_ifs with e f g
        · change mask (Y:=Y₂) (a.xy.fr.push (b.lab .e) (ω.1.2.1 i).2.2 (a.xy.fr.u x)) = _
          rw [Frame.push_on _ _ hx]; rfl
        · exact False.elim (f (m.mp e))
        · exact False.elim (e (m.mpr g))
        · rfl
      · rw [if_neg (h.untouched i hy), ih]
        simp only [Frame.push, if_neg hy]
    next hn =>
      change ¬ n < ω.1.1 at hn
      simp only [ih,dif_neg hn]
end Room
end Gate

#print axioms Gate.Room.stack
end FH.CT
