/-
The matched contact has exactly the correct outer coordinate. Membership in a tile with a legal foot gives membership in the cell provided the time avoids its bottom plane.
-/
import FH.C8_Map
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
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good)

def Align (W : Box) (b : Action) : Prop :=
  match b.f with
  | .x1lo => b.u.x.1 = W.x1
  | .x1hi => b.u.x.1 = W.x1 + W.L1 - 1
  | .x2lo => b.u.x.2 = W.x2
  | .x2hi => b.u.x.2 = W.x2 + W.L2 - 1
  | _ => False

theorem Align.lat (h : Align W b) : b.f.temporal = false := by
  unfold Align at h
  generalize b.f = f at h ⊢
  cases f <;> first | contradiction | rfl

theorem Align.inside (h : Align W b) (h1 : 0 < W.L1) (h2 : 0 < W.L2)
    (he : b.foot = faceFoot b.f b.u.x b.t) (hne : b.t ≠ W.t0)
    (hx : b.foot ∈ (⟨b.f,0,0,0⟩ : Tile).region W) : inB W b := by
  rw [he] at hx
  unfold Align at h
  generalize b.f = f at h hx
  simp only [inB,Box.sites,mem_product,mem_Ico,Box.t1]
  cases f <;> first | contradiction | skip
  all_goals
    simp [faceFoot,Tile.region,ivl1,ivl2,ivlt,xplane,tplane,-Int.cast_add] at hx
    exact ⟨by omega,lt_of_le_of_ne hx.2.1 (Ne.symm hne),hx.2.2⟩

namespace Fit
variable (g : Fit c Q V k)
local notation "C" => (coreBox V k g.big)
local notation "Wo" => (cell Q V k u)
include g

theorem align_out (hu : ∀ i, u i < 2^k) (h : Touch k u b.f) (ho : Outside C b) :
    Align Wo b := by
  have m := h.1
  obtain ⟨hx,hy,-⟩ := c0 Q V k u
  obtain ⟨ex,ey,-⟩ := g.ends hu
  unfold Outside at ho
  unfold Align
  generalize b.f = F at m ho ⊢
  cases F <;> simp only [axis,QG.SH.B.pos,Bool.false_eq_true,if_false,if_true] at ho m ⊢
  · rw [hx,m];exact ho.1.trans g.bounds.1.2
  · rw [ex,m,show (1:ℕ)+1 = 2 by rfl]
    have e := ho.1.trans g.bounds.1.1
    omega
  · rw [hy,m];exact ho.1.trans g.bounds.2.1.2
  · rw [ey,m,show (1:ℕ)+1 = 2 by rfl]
    have e := ho.1.trans g.bounds.2.1.1
    omega

theorem shell_good (hu : u ∈ skin (2^k)) (hd : Hops C d) (hw : WellFormed C (d.rcd ts))
    (hb : b ∈ old Wo (C8.outer d ts)) : Good Wo b := by
  have ht := g.touch_old hu hd hw hb
  obtain ⟨ha,hi⟩ := QG.SH.B.mem_old.mp hb
  obtain ⟨ho,_,_,hh,hf,hn⟩ := out_data hd hw ha
  have hal := g.align_out (mem_skin.mp hu).1 ht ho
  refine ⟨hi,hh,hal.lat,hn,hf,?_⟩
  unfold Align at hal
  generalize b.f = f at hal ⊢
  cases f <;> exact hal

theorem space (hu : ∀ i, u i < 2^k) : 0 < (Wo).L1 ∧ 0 < (Wo).L2 := by
  obtain ⟨hx,hy,-⟩ := c0 Q V k u
  obtain ⟨ex,ey,-⟩ := g.ends hu
  have a := g.x_strict (Nat.lt_succ_self (u 0)) (hu 0)
  have b := g.y_strict (Nat.lt_succ_self (u 1)) (hu 1)
  rw [Nat.succ_eq_add_one] at a b
  omega

end Fit
end FH.C8
#print axioms FH.C8.Fit.shell_good
