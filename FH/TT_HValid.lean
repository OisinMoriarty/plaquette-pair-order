/-
TT: copy of FH.CY_HValid with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Validity after rotation, and exact reversal of the discrete and continuous parts.
-/
import FH.TT_HMatch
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

theorem carry_valid (hD : D.Good) (a : Board d) (c : Fin (J+1)) (j : Fin (n+1))
    (h : Valid true (packet v η u)) : Valid true (a.move c j v η u) := by
  have h₀ : stk v η n = η := h.seam
  constructor
  · intro k z
    obtain ⟨x,rfl⟩ := a.site.surjective z
    obtain ⟨i,rfl⟩ := (advance j).surjective k
    have hh := match_all hD a c j h i
    rw [hh.footprint hD rfl,hh.before,hh.after,relocate_at,relocate_at]
    intro hn
    exact h.off i _ fun hx => hn (Finset.mem_image_of_mem _ hx)
  · intro k z
    obtain ⟨x,rfl⟩ := a.site.surjective z
    obtain ⟨i,rfl⟩ := (advance j).surjective k
    have hh := match_all hD a c j h i
    rw [hh.footprint hD rfl,hh.before,relocate_at,hh.held]
    intro hn
    simp only [Finset.mem_image,Equiv.apply_eq_iff_eq,exists_eq_right] at hn
    exact h.inp i x hn
  · intro z l
    obtain ⟨x,rfl⟩ := a.site.surjective z
    change relocate a.site (stk v η j) (a.site x) = some l → _
    rw [relocate_at]
    exact good_fail h j x l
  · change heldAt a j v η n = relocate a.site (stk v η j)
    funext z
    obtain ⟨x,rfl⟩ := a.site.surjective z
    rw [relocate_at]
    have := carry_left hD a j h₀ x j le_rfl
    rw [partition_at] at this
    exact this

theorem carry_back (hD : D.Good) (a : Board d) (j : Fin (n+1))
    (h : stk v η n = η) :
    relocate a.rev.site (heldAt a j v η (other j)) = η := by
  funext x
  change heldAt a j v η (other j) (a.site x) = _
  rw [carry_right hD a j v η x _ le_rfl,add_comm,partition_at,h]

theorem move_back (hD : D.Good) (a : Board d) (c : Fin (J+1)) (j : Fin (n+1))
    (h : Valid true (packet v η u)) :
    a.rev.move (other c) (other j) (a.letters j v) (relocate a.site (stk v η j))
      (spin c j u) = packet v η u := by
  change packet (a.rev.letters (other j) (a.letters j v))
    (relocate a.rev.site (heldAt a j v η (other j))) (spin (other c) (other j) (spin c j u))
    = packet v η u
  rw [Board.letters_back,carry_back hD a j (v:=v) (η:=η) h.seam,spin_back]

theorem transport_back (hD : D.Good) (a : Board d) (c : Fin (J+1))
    (hw : Valid true ω) (ht : Periodic J ω.2) :
    a.rev.transport (other c) (a.transport c ω) = ω := by
  rcases ω with ⟨⟨n,v,η⟩,u⟩
  obtain hh := (show Periodic J u from ht).slice c
  let j := splitIndex c u
  change a.rev.move (other c) (splitIndex (other c) (spin c j u)) (a.letters j v)
    (relocate a.site (stk v η j)) (spin c j u) = packet v η u
  rw [hh.spin.eq]
  exact move_back hD a c j (v:=v) (η:=η) (u:=u) hw

#print axioms carry_valid
#print axioms transport_back
end FH.CY.GT
