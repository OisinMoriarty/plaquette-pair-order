/-
The background charge includes the actual number of sites of a spatial section. This makes its divergence exactly zero even on a perturbed outside cell.
-/
import FH.C8_Table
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
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
open FH.QG.SH.B (diff)
variable {G : Type} [AddCommGroup G] {e : Letter → G}
open FH.QG.SH.B (plane side)
variable {F : Fin 3 → N3 → G} {z : Fin 3}


def aim (P : Params) (W : Box) (a : ℝ) (v : V3_D) (z : Fin 3) :=
  (if z = 2 then P.ν * W.sites.card else 0) + a * v z * W.s^2

def model (P : Params) (Q V : Box) (k : ℕ) (a : ℝ) (v : V3_D) (z : Fin 3) (u : N3) :=
  aim P (cell Q V k u) a v z

def top (f : Face) : Tile := ⟨f,0,0,0⟩
theorem top_at (f : Face) : top f ∈ tilesAt (top f).j := mem_tilesAt_D.mpr (by simp [top])
theorem top_all (P : Params) (W : Box) (f : Face) : top f ∈ allTiles P.B W :=
  all_at (top_at f) (Nat.zero_le _)
theorem top_width (W : Box) (f : Face) : (top f).width W = W.s := by simp [Tile.width,top]
theorem model_same (P : Params) (Q V : Box) (k : ℕ) (a : ℝ) (v : V3_D) (z : Fin 3) (u : N3) :
    model P Q V k a v z (nx z u) = model P Q V k a v z u := by
  unfold model aim
  by_cases hz : z = 2
  · subst z;rw [time_sites];rfl
  · simp only [hz,if_false];rfl

theorem model_flat (P : Params) (Q V : Box) (k : ℕ) (a : ℝ) (v : V3_D) (u : N3) :
    ofl (model P Q V k a v) u = 0 := by simp [ofl,model_same]

theorem level_model (P : Params) (Q V : Box) (k : ℕ) (a : ℝ) (v : V3_D) (u : N3) (f : Face) :
    model P Q V k a v (axis f) (plane u f) = aim P (cell Q V k u) a v (axis f) := by
  unfold plane
  split
  · exact model_same .. 
  · rfl

theorem aim_flux (hw : WellFormed W w) (hh : ∀ b ∈ w.acts, b.kind = .half)
    (f : Face) (P : Params) (a : ℝ) (v : V3_D) :
    |((amount Letter.n W w f : ℤ) : ℝ) - aim P W a v (axis f)| =
      |flux P W w (top f) - a * f.dot v * W.s^2| := by
  have h := feetOn_of_wf _ hw (by rw [QG.SH.B.no_add hh];simp)
  have emp (f : Face) (hf : f.temporal = true) : side w f = [] := by
    refine cut_empty (L:=w.acts) fun b hb he => ?_
    have q := ((hw _ hb).2.2.2.1 (hh _ hb)).1
    rw [he,hf] at q; contradiction
  have ts (f : Face) (ht : f.temporal = true) := QG.SH.B.top_sites ht W
  unfold amount aim top
  cases f <;>
    simp only [axis,QG.SH.B.pos,Face.temporal,flux,NP,QG.SH.B.root_side h,ts .tlo rfl,ts .thi rfl,
      emp .tlo rfl,emp .thi rfl,Face.dot,if_true,Bool.false_eq_true,if_false,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
      show Face.thi ≠ Face.tlo by decide,sumDn,show diff Letter.n = (fun b : Action => b.u.a'.n - b.u.a.n) from rfl,Unit1.dn,count,List.map_nil,List.sum_nil,
      Int.cast_zero,Int.cast_neg] <;>
    solve | rfl | (rw [← abs_neg];congr 1; ring_nf) | (congr 1; ring_nf)

end FH.C8
#print axioms FH.C8.aim_flux
