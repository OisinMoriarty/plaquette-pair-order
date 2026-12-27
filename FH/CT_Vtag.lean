import FH.CT_Seen
import FH.CT_Scale
import FH.CT_Order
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
lemma slide_v (s : a.Spare) (i : Fin ω.1.1) (χ : Bool) {x : Sl d}
    (hx : x ∈ (Y₁).X (ω.1.2.1 i).1)
    {l r : Letter} {n : ℤ} {z : Token d J}
    (hz : V ((Y₁).X (ω.1.2.1 i).1) x (lvl χ (ω.2 i)) (ω.2 i) l r n z) :
    V ((Y₂).X ((a.move b ε hor ω).1.2.1 i).1) (a.xy.fr.u x) (lvl χ (ω.2 i)+a.k)
      (ω.2 i+a.k) l r n (a.tok z) := by
  have ht := a.int _ (h.spot i).2
  have kt := cut_fin (h.s.1 i).1.le (h.s.1 i).2
  have g := lvl_band χ (ω.2 i)
  have e₁ := s.point x (t:=ω.2 i) (by omega) (by omega)
  have e₂ := s.st x (l:=lvl χ (ω.2 i)) (by omega) (by omega)
  rcases hz with m|m|m|m|⟨p,hm,m⟩ <;> subst z
  · exact .inl (Prod.ext e₁.symm rfl)
  · exact .inr (.inl (Prod.ext e₂.symm rfl))
  · exact .inr (.inr (.inl (Prod.ext e₁.symm rfl)))
  · exact .inr (.inr (.inr (.inl (Prod.ext e₂.symm rfl))))
  · refine .inr (.inr (.inr (.inr ⟨p,?_,?_⟩)))
    · rw [side (a:=a) ((h.spot i).1 hx) ((h.spot i).1 hm)
          (i:=p.1) (j:=tj J (lvl χ (ω.2 i))) rfl]
      exact (h.member i ((h.spot i).1 hm)).2 hm
    · refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
      change tj K (lvl χ (ω.2 i)+a.k - if p.2 then 1 else 0) =
        a.clk.u (tj J (lvl χ (ω.2 i) - if p.2 then 1 else 0))
      rw [s.fwd (by split <;> omega) (by split <;> omega)]
      congr 1; omega

lemma vertex (s : a.Spare) {χ : Bool} {z : Token d J} (m : hasV b ε hor d J ω χ z) :
    hasV b ε hor e K (a.move b ε hor ω) χ (a.tok z) := by
  obtain ⟨i,x,hx,hz⟩ := m
  have u := (h.spot i).1 hx
  refine ⟨i,a.xy.fr.u x,(h.member i u).2 hx,?_⟩
  rw [h.input i u,h.output i u]
  have e : ((a.move b ε hor ω).1.2.1 i).1.src = (ω.1.2.1 i).1.src := a.xy.src _
  rw [e,show (a.move b ε hor ω).2 i = ω.2 i + a.k from rfl,lvl_slide]
  exact h.slide_v s i χ hx hz

end Room
end Gate

#print axioms Gate.Room.vertex
end FH.CT
