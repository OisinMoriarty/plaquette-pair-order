/-
The side schedules used in the proof are single unpinned units. Reflection and temporal cuts keep this property, so each schedule is realised by an unrestricted record.
-/
import FH.DT_MirrorDouble
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Mirror
open Classical FH.F4 FH.BR Transfer Temporal
variable {Q B : Box} {P : Params} {Φ : FHG.MPot} {ε : ℝ} {X : Finset Cell}
variable {s t r : ℝ} {j : ℤ} {a : Site} {h h' : History} {L : List Ev} {l π : List Timed} {w v : Word}


structure Wall (Q : Box) (π : List Timed) : Prop extends Side Q π where
  unit : ∀ q ∈ π, ∃ u, q.us = [u] ∧ q.pin = false

def actionOf (q : Timed) : Action := ⟨q.t,q.us.headD ⟨0,.e,.e⟩,.x1lo,(0,0),.half⟩
def record (π : List Timed) (w v : Word) : Record := ⟨w,v,π.map actionOf⟩

namespace Wall
variable (p : Wall Q π)
include p

theorem left (hs : Interior Q t) : Wall (first Q hs) (before t π) :=
  ⟨p.toSide.left hs,fun q hq => p.unit q (List.mem_filter.1 hq).1⟩

theorem right (hs : Interior Q t) : Wall (last Q hs) (after t π) :=
  ⟨p.toSide.right hs,fun q hq => p.unit q (List.mem_filter.1 hq).1⟩

theorem reflect (j : ℤ) (u : (j:ℝ) = 2*Q.t0) : Wall (twice Q) (doubled j π) := by
  refine ⟨(splice p.toSide j u).1,?_⟩
  intro q hq
  rcases List.mem_append.1 hq with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.1 h
    obtain ⟨y,hy,hb⟩ := p.unit x hx
    exact ⟨y.flip,by simp [act,hy],hb⟩
  exact p.unit _ h

theorem realise (w v : Word) : (record π w v).timed = π := by
  rw [Record.timed,record]
  simp only [List.map_map]
  conv_rhs => rw [← List.map_id π]
  refine List.map_congr_left ?_
  rintro ⟨t,l,b⟩ h
  obtain ⟨u,rfl,rfl⟩ := p.unit _ h
  rfl

theorem unrestricted (h : 0 ≤ s) (w v : Word) : Unrestricted s Q (record π w v) := by
  intro i hi
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hi
  obtain ⟨u,hu,_⟩ := p.unit _ hq
  have a : (actionOf q).u = u := by simp [actionOf,hu]
  have b := p.loc q hq u (by simp [hu])
  obtain ⟨k,m⟩ := Finset.mem_filter.1 b
  rw [a]
  refine ⟨k,(p.live q hq).1,(p.live q hq).2,?_⟩
  rcases m with m|m|m|m
  · exact ⟨.x1lo,by simp [faceDepth,m,h]⟩
  · exact ⟨.x1hi,by unfold faceDepth; rw [m]; push_cast; linarith⟩
  · exact ⟨.x2lo,by simp [faceDepth,m,h]⟩
  · exact ⟨.x2hi,by unfold faceDepth; rw [m]; push_cast; linarith⟩

end Wall
end Mirror
end FH.DT
#print axioms FH.DT.Mirror.Wall.unrestricted

