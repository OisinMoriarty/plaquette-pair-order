/-
TT: copy of FH.CY_HMove with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
Transport of the discrete letter data and an entire ordered chamber.
-/
import FH.TT_HBoard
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

def Board.onVertex (a : Board d) (w : (Ysy b ε hor d).V) : (Ysy b ε hor d).V :=
  (a.route.letM w.1,relocate a.site w.2.1,relocate a.site w.2.2)

theorem Board.back (a : Board d) (w : (Ysy b ε hor d).V) :
    a.rev.onVertex (a.onVertex w) = w := by
  refine Prod.ext (a.letter_back D _) (Prod.ext ?_ ?_)
  · exact (relocate a.site).symm_apply_apply _
  exact (relocate a.site).symm_apply_apply _

theorem Board.hits (a : Board d) (hD : D.Good) (w : (Ysy b ε hor d).V) (x : Sl d) :
    a.site x ∈ 𝐘.X (a.onVertex w).1 ↔ x ∈ 𝐘.X w.1 := by
  have ht := (translate_matrix (s:=FHG.tor d) (r:=a.route) (e:=a.site) (D:=D) (l:=w.1) hD rfl
    (a.addressed D _) ε hor).1
  change a.site x ∈ (a.route.letM w.1).X D ↔ x ∈ w.1.X D
  rw [ht,image_dec _ (inferInstanceAs (DecidableEq (Sl d))),Finset.mem_image]
  exact ⟨fun ⟨z,hz,he⟩ => a.site.injective he ▸ hz,fun hx => ⟨_,hx,rfl⟩⟩

def Board.letters (a : Board d) (j : Fin (n+1)) (v : Fin n → (Ysy b ε hor d).V)
    (i : Fin n) := a.onVertex (v ((advance j).symm i))

theorem Board.letter_at (a : Board d) (j : Fin (n+1)) (v : Fin n → (Ysy b ε hor d).V)
    (i : Fin n) : a.letters j v (advance j i) = a.onVertex (v i) := by
  rw [letters,Equiv.symm_apply_apply]

theorem Board.letters_back (a : Board d) (j : Fin (n+1)) (v : Fin n → (Ysy b ε hor d).V) :
    a.rev.letters (other j) (a.letters j v) = v := by
  funext i
  rw [letters,advance_other,Equiv.symm_symm,letter_at,back]

def Board.move (a : Board d) (c : Fin (J+1)) (j : Fin (n+1))
    (v : Fin n → (Ysy b ε hor d).V) (η : Sl d → Option b.Λ)
    (u : Fin n → ℝ) : (Ysy b ε hor d).Ω :=
  ⟨⟨n,a.letters j v,relocate a.site (stk v η j)⟩,spin c j u⟩

def Board.transport (a : Board d) (c : Fin (J+1))
    (ω : (Ysy b ε hor d).Ω) : (Ysy b ε hor d).Ω :=
  a.move c (splitIndex c ω.2) ω.1.2.1 ω.1.2.2 ω.2

theorem Slice.transport (h : Slice c j u) (a : Board d)
    (v : Fin n → (Ysy b ε hor d).V) (η : Sl d → Option b.Λ) :
    a.transport c (⟨⟨n,v,η⟩,u⟩ : (Ysy b ε hor d).Ω) = a.move c j v η u := by
  simp only [Board.transport,h.eq]

#print axioms Board.hits
#print axioms Slice.transport
end FH.CY.GT
