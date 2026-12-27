/-
A wall agrees with a core crossing exactly when it reads the outer halves on the face and the end words at temporal contacts. This implies all the shared-wall identities used by the cost argument.
-/
import FH.C8_Opp
import FH.SH_BNet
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

structure Reads (W : Box) (w : Record) (f : Face) (d : CoreDatum) (ts : Fin d.n → ℝ) : Prop where
  acts : ∀ T ∈ tilesAt T.j, T.f = f → onTile W w T = onTile W (outer d ts) T
  lo : f = .tlo → ∀ x ∈ W.sites, w.wlo x = d.whi x
  hi : f = .thi → ∀ x ∈ W.sites, w.whi x = d.wlo x

theorem Reads.clock (he : Reads W w f d ts) (hd : Hops Qc d) (hw : WellFormed W w)
    (hh : ∀ b ∈ w.acts, b.kind = .half) :
    (raw w f).clock.Sublist (d.rcd ts).clock := by
  have hf := feetOn_of_wf _ hw (by rw [QG.SH.B.no_add hh];simp)
  have hc : (d.rcd ts).clock = (outer d ts).acts.map (·.t) := by
    rw [Dual.clock (hd.dual ts),Record.clock,
      List.filter_eq_self.2 (fun b hb => by simp [datum_half d ts b hb])]
  rw [QG.SH.B.raw_clock hh,QG.SH.B.clock,← QG.SH.B.root_side hf,
    he.acts _ (mem_tilesAt_D.mpr (by simp)) rfl,hc]
  exact List.filter_sublist.map _

theorem Reads.shared (g : Mesh P c Q V k) (ht : Touch k u f)
    (he : Reads (sub V k u) w f d ts) (hd : Hops Qc d)
    (hw : WellFormed (sub V k u) w) (hh : ∀ b ∈ w.acts, b.kind = .half) :
    Shared P V k u w (d.rcd ts) f := by
  have M : ∀ T ∈ allTiles P.B (sub V k u), T.f = f →
      Mirror (sub V k u) w T (pair V k u T).1 (d.rcd ts) (pair V k u T).2 := by
    intro T hT hf
    subst f
    have hT' := (mem_allTiles hT).2
    refine ⟨rfl,rfl,?_,ht.sites g hT',?_,?_⟩
    · rw [he.acts _ hT' rfl]
      exact Dual.tile (hd.dual ts) (ht.region g hT').symm
    · exact fun h x hx => he.lo h x (mem_filter.mp hx).1
    · exact fun h x hx => he.hi h x (mem_filter.mp hx).1
  exact ⟨ht,hw,hh,he.clock hd hw hh,
    fun t m h => (M t m h).kp, fun t m h => (M t m h).flux_eq _,
    fun t m h => (M t m h).bad _ _⟩

end FH.C8
#print axioms FH.C8.Reads.shared
