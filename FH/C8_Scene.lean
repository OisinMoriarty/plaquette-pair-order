/-
The inherited record is supported exactly on pinned faces and has legal half actions in each shell cell.
-/
import FH.C8_Class
import FH.C8_Source
import FH.C8_Plan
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


structure Scene (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (l : Face → ℝ) (a ω : ℝ) (v : V3_D) (d : CoreDatum) (ts : Fin d.n → ℝ) : Prop
    extends Frame Pal P c Q V k lam l where
  hd : Hops (coreBox V k hk) d
  hr : X.CoreRec P a ω v V k hk (d.rcd ts)

def Moves (k : ℕ) (u : N3) (W : Box) (E : List Ev) :=
  ∀ b ∈ hv W E, Loose k u b.f
structure Ends (Q C : Box) (lam : Record) (d : CoreDatum) (W₀ : ℝ → Word) : Prop where
  w0 : ∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x
  w1 : ∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x
  lo : ∀ x ∈ C.sites, W₀ C.t0 x = d.wlo x
  hi : ∀ x ∈ C.sites, W₀ C.t1 x = d.whi x

theorem split_old : old W (inherited lam d ts) = old W lam ++ old W (C8.outer d ts) := by
  simp only [old,inherited,List.filter_append]

namespace Scene
variable (g : Scene Pal P c Q V k hk lam l a ω v d ts)
local notation "Wo" => (cell Q V k u)
local notation "C" => (coreBox V k hk)
local notation "rr" => (inherited lam d ts)
include g

theorem enough : 5 ≤ 2^k := by have := g.toFit.num;omega
theorem inherited_good (hu : u ∈ skin (2^k)) (hb : b ∈ old Wo rr) :
    Good Wo b ∧ ¬ Loose k u b.f := by
  rw [split_old,List.mem_append] at hb
  rcases hb with hb|hb
  · obtain ⟨h,r⟩ := g.toFit.rim_good (mem_skin.mp hu).1 g.reg hb
    exact ⟨h,r.fixed⟩
  · exact ⟨g.toFit.shell_good hu g.hd g.hr.2.2.2.wf hb,
      (g.toFit.touch_old hu g.hd g.hr.2.2.2.wf hb).fixed g.enough⟩

theorem rim_only (hu : u ∈ skin (2^k)) (hf : Rim (2^k) u f)
    (hb : b ∈ old Wo (C8.outer d ts)) : b.f ≠ f := by
  rintro rfl
  exact (g.toFit.touch_old hu g.hd g.hr.2.2.2.wf hb).mid g.enough |>.no_rim _ hf

theorem contact_only (ht : Touch k u f) :
    old Wo rr = old Wo (C8.outer d ts) := by
  rw [split_old,g.toFit.old_empty (ht.mid g.enough) g.reg,List.nil_append]

end Scene
end FH.C8
#print axioms FH.C8.Scene.inherited_good
