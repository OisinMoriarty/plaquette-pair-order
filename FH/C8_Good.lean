/-
Translate all tests in the definition of a good core. No sorting assumption is needed on the record.
-/
import FH.C8_Tiles
import FH.X_D17pp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open FH.QG.SH.B
variable {z : Site} {j : ℤ} {W : Box} {r : Record} {d : CoreDatum} {ts : Fin d.n → ℝ}
  {v : V3_D} {a ω : ℝ} {hk : 5 ≤ k}


open Classical
namespace Place
variable (h : Place V W z j)
include h

theorem rec_good (hr : X.CoreRec P a ω v V k hk r) :
    X.CoreRec P a ω v W k hk (shR z j r) := by
  obtain ⟨hh,hn,hp,hg⟩ := hr
  have hc := h.core hk
  have hw := hc.wf hg.wf hh
  have he : ∀ b ∈ r.acts, b.foot = faceFoot b.f b.u.x b.t := by
    intro b hb
    exact (congrArg Action.foot (fill_out hb (hh b hb) hg.wf).2).symm
  have same (Q : Box) (T : Tile) := ((moved_place Q j h.dx h.dy).wall r T.f).copy (P:=P) he
  have kp (p : Box × Tile) :
      KP (push z j p).1 (shR z j r) (push z j p).2 = KP p.1 r p.2 := (same _ p.2).kp _ rfl
  have bad (p : Box × Tile) : Bad P P.h₀ (push z j p).1 (shR z j r) (push z j p).2 ↔
      Bad P P.h₀ p.1 r p.2 := (same _ p.2).bad _ rfl
  have fl (p : Box × Tile) :
      flux P (push z j p).1 (shR z j r) (push z j p).2 = flux P p.1 r p.2 := (same _ p.2).flux _ rfl
  refine ⟨shift_half z j hh,(hc.nets r).1.trans hn,(hc.nets r).2.trans hp,
    hw,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.s]
    convert hg.t2 using 2
    exact congrArg Nat.cast (h.fsum P k _ _ _ _ (fun p => Iff.rfl) kp)
  · rw [shift_clock,h.s]
    constructor
    · exact hg.t3.1.map (add_left_injective (j:ℝ))
    · intro t ht i hi
      obtain ⟨s,hs,rfl⟩ := List.mem_map.1 ht
      rw [h.pt,add_sub_add_right_eq_sub]
      exact hg.t3.2 s hs i hi
  · rw [shift_clock,gaps_shift,h.s];exact hg.t4
  · intro p hm hb
    rw [h.tiles] at hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    rw [h.s];exact hg.t6a q hq ((bad q).mp hb)
  · rw [h.s]
    refine le_trans (le_of_eq ?_) hg.t6b
    exact h.fsum P k _ _ _ _ bad (fun p => rfl)
  · rw [h.s]
    refine le_trans (le_of_eq ?_) hg.t7
    refine h.fsum P k _ _ _ _ (fun p => Iff.rfl) ?_
    intro p
    rw [kp]
    rfl
  · rw [h.s]
    refine le_trans (le_of_eq ?_) hg.trace
    refine h.sum P k _ _ ?_
    intro p
    rw [fl]
    rfl

theorem datum (hr : X.CoreRec P a ω v V k hk (d.rcd ts)) :
    X.CoreRec P a ω v W k hk ((plus z d).rcd (plusT j ts)) := by
  rw [as_record]
  exact h.rec_good hr

end Place
end FH.C8
#print axioms FH.C8.Place.datum
