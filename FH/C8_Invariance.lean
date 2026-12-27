/-
Transport an entire record by periods, including the outer labels of all crossing moves. All wall tests agree on corresponding subcubes.
-/
import FH.C8_Gap
import FH.C8_Family
import FH.SH_BMatch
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


theorem shift_clock (z : Site) (j : ℤ) (r : Record) :
    (shR z j r).clock = r.clock.map (· + (j:ℝ)) := by
  simp only [Record.clock,shR,List.filter_map,List.map_map];rfl

theorem shift_half (z : Site) (j : ℤ) (hr : ∀ a ∈ r.acts, a.kind = .half) :
    ∀ a ∈ (shR z j r).acts, a.kind = .half := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
  exact hr b hb

namespace Place
variable (h : Place V W z j)
include h

theorem hops (hd : Hops V d) : Hops W (plus z d) := by
  intro i
  obtain ⟨hi,ho,hp,hm⟩ := hd i
  refine ⟨(h.tr.mem _).2 hi,mt (h.tr.mem _).1 ho,?_,hm⟩
  change (match d.f i with
    | .x1lo => nbr (R3.eAdd z (d.out i).x) true = R3.eAdd z (d.inn i).x
    | .x2lo => nbr (R3.eAdd z (d.out i).x) false = R3.eAdd z (d.inn i).x
    | .x1hi => nbr (R3.eAdd z (d.inn i).x) true = R3.eAdd z (d.out i).x
    | .x2hi => nbr (R3.eAdd z (d.inn i).x) false = R3.eAdd z (d.out i).x
    | _ => False)
  cases hf : d.f i <;> rw [hf] at hp <;> dsimp only at hp ⊢ <;>
    first | contradiction | (rw [← hp];exact nbr_sh ..)

theorem wall (r : Record) (f : Face) : Wall V r W (shR z j r) f z := by
  refine ⟨h.toShift,?_,fun _ x _ => ?_,fun _ x _ => ?_⟩
  · rw [h.t0,add_sub_cancel_left]
    simp only [side,shR,List.filter_map];exact List.Perm.refl _
  · simp [shR]
  · simp [shR]

theorem nets (r : Record) : netCount W (shR z j r) = netCount V r ∧
    netParity W (shR z j r) = netParity V r := by
  simp only [netCount,netParity,shR,h.tr.img,count,parity,Finset.sum_map,Equiv.coe_toEmbedding,
    Equiv.symm_apply_apply,sumDn,List.map_map]
  exact ⟨rfl,rfl⟩

theorem wf (hw : WellFormed V r) (hr : ∀ a ∈ r.acts, a.kind = .half) :
    WellFormed W (shR z j r) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
  obtain ⟨hi,ht,hu,hf,hb'⟩ := hw _ hb
  have hh := hr b hb
  refine ⟨(h.tr.mem _).2 hi,?_,?_,hf,fun _ => ?_⟩
  · rw [h.t0];exact add_lt_add_right ht _
  · rw [h.tr.t1];exact add_lt_add_right hu _
  · specialize hb' (by simp [hh])
    dsimp only [Action.shiftBy]
    generalize b.f = f at hb' ⊢
    cases f <;> simp only [faceFoot,h.x1,h.x2,h.L1,h.L2,hh,forall_const] at hb' ⊢
    all_goals first | rfl | exact ⟨trivial,by linarith [hb'.2]⟩
end Place
end FH.C8
#print axioms FH.C8.Place.wf
