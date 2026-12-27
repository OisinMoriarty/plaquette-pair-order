/-
Cancellation of all spatial seam signs over a closed primitive word; temporal reindexing is unrestricted.
-/
import FH.CY_ZTurn
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC FH.PB FH.AR
variable {d : ℕ} [NeZero d] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {i : Fin ω.1.1} {x : Sl d}
local notation "𝐘" => Ysy b ε hor d

variable {e : Sl d ≃ Sl d} {r : Route (FHG.tor d) (FHG.tor d)}
    {j : Fin ν.1.1}

def signedVertex (ω : (Ysy b ε hor d).Ω) (y : Fld) (i : Fin ω.1.1) :=
  AR.sg (sgnv ω i) * ((D.τ : ℂ) * Lt.fy y (ω.1.2.1 i).1 *
    sit b (FHG.tor d) ((ω.1.2.1 i).1.mat D ε hor) (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1)

def priceVertex (ω : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) :=
  ‖(Ysy b ε hor d).m0 (ω.1.2.1 i).1 (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1‖ +
  ‖(Ysy b ε hor d).m1 (ω.1.2.1 i).1 (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1‖

theorem VertexMatch.signed (h : VertexMatch r e ω ν i j)
    (hD : D.Good) (he : r.fr.u = e) (hw : Valid true ω) (hn : Valid true ν) (y : Fld) :
    signedVertex ν y j = AR.sg (supportSign (s:=FHG.tor d) b e (intoS ω i) +
      supportSign (s:=FHG.tor d) b e (fromS ω i)) * signedVertex ω y i := by
  have e₁ : intoS ν j = relocate e (intoS ω i) := by
    rw [intoS,h.after];exact h.install_eq hD he _
  have e₂ : fromS ν j = relocate e (fromS ω i) := by
    rw [fromS,h.before];exact h.install_eq hD he _
  have f := full_entry hD hn j
  erw [e₁,e₂,h.letter,letter_move (l:=(ω.1.2.1 i).1) hD he h.addresses,full_entry hD hw i] at f
  unfold signedVertex
  rw [h.letter,Route.fy]
  calc
    _ = (D.τ * Lt.fy y (ω.1.2.1 i).1) * (AR.sg (sgnv ν j) *
        sit b (FHG.tor d) ((r.letM (ω.1.2.1 i).1).mat D ε hor)
          (ν.1.2.1 j).2.2 (ν.1.2.1 j).2.1) := by ring
    _ = _ := by rw [← f];ring

omit [NeZero d] in
theorem VertexMatch.price (h : VertexMatch r e ω ν i j)
    (hD : D.Good) (he : r.fr.u = e) :
    priceVertex ν j = priceVertex ω i := by
  have ht := letter_norm (l:=(ω.1.2.1 i).1) hD he h.addresses ε hor b
    (ω.1.2.1 i).2.2 (ω.1.2.1 i).2.1
  unfold priceVertex
  rw [h.letter,h.after,h.before]
  dsimp only [Ysy]
  rw [Route.skew,Route.deg]
  split <;> simp only [norm_mul] <;> erw [ht]

theorem signed_cycle (hD : D.Good) (he : r.fr.u = e)
    (hw : Valid true ω) (hn : Valid true ν)
    (q : Fin ω.1.1 ≃ Fin ν.1.1) (h : ∀ i, VertexMatch r e ω ν i (q i)) (y : Fld) :
    ∏ j, signedVertex ν y j = ∏ i, signedVertex ω y i := by
  rw [← Equiv.prod_comp q,← one_mul (∏ i, signedVertex ω y i),← sign_loop hD hw e,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (h i).signed hD he hw hn y

#print axioms signed_cycle
#print axioms VertexMatch.price
end FH.CY.GT
