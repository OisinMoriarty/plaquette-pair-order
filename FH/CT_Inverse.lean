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

lemma outer (i : Fin ω.1.1) (x : Sl d) (hx : x ∉ a.xy.fr.X) :
    (ω.1.2.1 i).2.1 x = b.lab .e ∧ (ω.1.2.1 i).2.2 x = b.lab .e :=
  h.v.off i x (fun e => hx ((h.spot i).1 e))

lemma disc_back : a.rev.disc b ε hor (a.disc b ε hor ω.1) = ω.1 := by
  have u : ∀ i : Fin ω.1.1, a.rev.atom b ε hor (a.atom b ε hor (ω.1.2.1 i)) = ω.1.2.1 i := by
    intro i
    simp only [atom,rev]
    rw [Route.letM_back a.inv (D:=D) (h.spot i).1,a.inv]
    exact Prod.ext rfl (Prod.ext
      (Frame.push_back (a:=a.xy.fr) (fun x hx => (h.outer i x hx).1))
      (Frame.push_back (a:=a.xy.fr) (fun x hx => (h.outer i x hx).2)))
  have v : a.rev.xy.fr.push none (a.xy.fr.push none ω.1.2.2) = ω.1.2.2 := by
    rw [show a.rev.xy.fr = a.xy.fr.rev from a.inv]
    exact Frame.push_back (fun x _ => h.base x)
  simp only [disc,v,u]

lemma round_trip : a.rev.move b ε hor (a.move b ε hor ω) = ω := by
  obtain ⟨⟨n,v,m⟩,t⟩ := ω
  have u := h.disc_back
  unfold move
  dsimp only
  have k : a.rev.k = -a.k := rfl
  simp only [k,Int.cast_neg,add_neg_cancel_right]
  exact Sigma.ext u HEq.rfl

lemma simplex : (a.move b ε hor ω).2 ∈ Simp ω.1.1 K := by
  refine ⟨fun i => ?_, fun i j hij => add_lt_add_right (h.s.2 hij) _⟩
  obtain ⟨p,q,_⟩ := slide (h.s.1 i).1.le (h.s.1 i).2 (h.spot i).2
  exact ⟨p,q⟩

end Room
end Gate

#print axioms Gate.Room.disc_back
#print axioms Gate.Room.round_trip
end FH.CT
