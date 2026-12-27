/-
Identical tests on opposite faces. Flux changes sign, the elementary count does not, and the two bad-tile predicates agree for every threshold.
-/
import FH.C8_Dual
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
  {L L' : List Action} {t : ℝ}variable {U : Tile} {h : ℝ}

structure Mirror (W : Box) (w : Record) (T : Tile) (V : Box) (r : Record) (U : Tile) : Prop where
  face : U.f = T.f.opp
  widths : U.width V = T.width W
  dual : List.Forall₂ Dual (onTile W w T) (onTile V r U)
  sites : T.f.temporal = true → U.sites V = T.sites W
  lo : T.f = .tlo → ∀ x ∈ T.sites W, w.wlo x = r.whi x
  hi : T.f = .thi → ∀ x ∈ T.sites W, w.whi x = r.wlo x

namespace Mirror
variable (m : Mirror W w T V r U)
include m

theorem kp : KP W w T = KP V r U := m.dual.length_eq

theorem temporal (hf : T.f.temporal = true) {x y : Word}
    (hw : ∀ a ∈ T.sites W, x a = y a) :
    NP W x T = NP V y U ∧ (Mobile (T.sites W) x ↔ Mobile (U.sites V) y) := by
  rw [NP,NP,m.sites hf]
  exact ⟨sum_congr rfl (fun a ha => congrArg Letter.n (hw a ha)),
    mobile_congr hw,mobile_congr (fun a ha => (hw a ha).symm)⟩

theorem flux_eq (P : Params) : flux P W w T = -flux P V r U := by
  unfold flux
  rw [m.face,Dual.sum m.dual]
  cases hf : T.f <;> simp only [Face.opp,Int.cast_neg]
  · have ht : T.f.temporal = true := by rw [hf];rfl
    rw [(m.temporal ht (m.lo hf)).1,m.sites ht];ring
  · have ht : T.f.temporal = true := by rw [hf];rfl
    rw [(m.temporal ht (m.hi hf)).1,m.sites ht];ring

theorem bad (P : Params) (h : ℝ) : Bad P h W w T ↔ Bad P h V r U := by
  unfold Bad
  rw [m.widths,m.face,m.flux_eq,abs_neg]
  have opp : T.f.opp.temporal = T.f.temporal := by cases T.f <;> rfl
  rw [opp]
  by_cases hf : T.f.temporal = true
  · rw [if_pos hf,if_pos hf,m.sites hf]
    have h1 : T.f = .tlo ∨ T.f = .thi := by
      generalize T.f = f at hf ⊢
      cases f <;> simp [Face.temporal] at hf ⊢
    rcases h1 with e|e
    · obtain ⟨a,b⟩ := m.temporal hf (m.lo e)
      rw [m.sites hf] at b
      simp only [e,Face.opp,if_true,reduceCtorEq,if_false,a,b]
    · obtain ⟨a,b⟩ := m.temporal hf (m.hi e)
      rw [m.sites hf] at b
      simp only [e,Face.opp,if_true,reduceCtorEq,if_false,a,b]
  · rw [if_neg hf,if_neg hf]
    refine exists_congr fun t => ?_
    rw [Dual.trunc m.dual (fun x => decide (x < t)),Dual.trunc m.dual (fun x => decide (t ≤ x))]
    simp
end Mirror
end FH.C8
#print axioms FH.C8.Mirror.bad
