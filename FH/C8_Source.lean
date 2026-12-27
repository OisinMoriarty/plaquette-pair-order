/-
On a shell cell the fixed moves contribute precisely the inherited halves from outside the core. This is an ordered list identity, including away from the integration domain.
-/
import FH.C8_Reads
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
  {L L' : List Action} {t : ℝ}open FH.QG.SH.B (old layer)
variable {W₀ : ℝ → Word} {E : List Ev}

def inherited (lam : Record) (d : CoreDatum) (ts : Fin d.n → ℝ) : Record :=
  {lam with acts := lam.acts ++ (C8.outer d ts).acts}

theorem Crossing.shell {x y : Unit1} (h : Crossing Qc x y f) (t : ℝ)
    (ho : W.t0 < t → t < W.t1 → x.x ∉ W.sites) :
    hv1 W (t,hop x y f) = [elm t y f.opp].filter (fun b => inB W b) := by
  by_cases ht : W.t0 < t ∧ t < W.t1
  · have hu := ho ht.1 ht.2
    by_cases hw : y.x ∈ W.sites
    · rw [h.other hu hw ht];simp [inB,elm,hw,ht]
    have p := h.pos
    cases f <;> simp only at p <;> first | contradiction | simp [hv1,hop,elm,ht,hu,hw,p,inB]
  · cases f <;> simp [hv1,hop,ht,inB,elm]

namespace Fit
variable (g : Fit c Q V k) (hu : u ∈ skin (2^k))
local notation "C" => (coreBox V k g.big)
local notation "Wo" => (cell Q V k u)
include g hu
theorem dis {x : Site} (hs : x ∈ (C).sites) (ht : (C).t0 < t ∧ t < (C).t1)
    (h : (Wo).t0 < t ∧ t < (Wo).t1) : x ∉ (Wo).sites := by
  obtain ⟨i,rfl⟩ := ix_onto hu
  intro hm
  have e := g.layout.D.dis none (mem_univ _) (some i) (mem_univ _) _ _ hs ht hm h
  contradiction

theorem fixed_hv (hd : Hops C d) (hw : WellFormed C (d.rcd ts)) :
    hv Wo (lst ts (moves d)) = old Wo (C8.outer d ts) := by
  have one (i : Fin d.n) := (hd i).shell (W:=Wo) (ts i)
    (fun h t => g.dis hu (hd i).inn (times hw i) ⟨h,t⟩)
  simp only [hv,lst,old,C8.outer,List.ofFn_eq_map,List.flatMap_map]
  induction List.finRange d.n with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_cons,← List.singleton_append,List.filter_append]
    exact congrArg₂ List.append (one i) ih

theorem endpoint (hd : Hops C d) (hw : WellFormed C (d.rcd ts)) :
    endpoints W₀ lam (lst ts (moves d) ++ E) Wo =
      layer Wo (inherited lam d ts) W₀ E := by
  have e : hv Wo (lst ts (moves d) ++ E) = old Wo (C8.outer d ts) ++ hv Wo E := by
    rw [← g.fixed_hv hu hd hw,hv,hv,hv,List.flatMap_append]
  simp only [endpoints,layer,recP,e,old,inherited,List.filter_append,List.append_assoc]
end Fit
end FH.C8
#print axioms FH.C8.Fit.endpoint
