/-
FH.BP_Prescribed. Identify the graph contribution in the actual prescribed list. A time equal to the trial upper face is deliberately excluded here.
-/
import FH.BP_Graph
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {G : Graph} {lam : Record}

def noOld (R : Box) (lam : Record) : Prop :=
  ∀ a ∈ lam.acts, a.kind ≠ .cap → a.u.x ∉ R.sites

def fresh (R : Box) (G : Graph) := ∀ i, (G.node i).time ≠ R.t1

theorem node_entries (h : sub Q R) (f : fresh R G) (l : List (Fin G.N)) :
    (((l.filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?).map (slice R)).sum =
      (l.map fun v => if (G.node v).In R then (G.node v).dpar else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases hi : (G.node i).In Q
    · rw [List.filter_cons_of_pos (by simpa using hi)]
      cases e : G.node i with
      | station x j =>
        rw [List.filterMap_cons_none (by simp [e,Node.timed?]),ih]
        simp [Node.dpar]
      | phys x u a a' s b =>
        have t := f i
        simp only [e,Node.time] at t
        rw [List.filterMap_cons_some (b:=⟨u,[⟨x,a,a'⟩],s != 0⟩) (by simp [e,Node.timed?]),
          List.map_cons,List.sum_cons,ih]
        have k : u ≤ R.t1 ↔ u < R.t1 := (le_iff_lt_or_eq).trans (or_iff_left t)
        by_cases hx : x ∈ R.sites <;>
          simp [slice,step,parStep,Node.In,Node.site,Node.time,Node.dpar,k,hx,Unit1.dpar]
    · have m : ¬ (G.node i).In R := fun w => hi (h _ w)
      rw [List.filter_cons_of_neg (by simpa using hi),ih,if_neg m,zero_add]

theorem wall_entries (p : noOld R lam) :
    (((lam.acts.filter fun a => a.kind ≠ .cap).map fun a =>
      (⟨a.t,[a.u],false⟩ : Timed)).map (slice R)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem,kind⟩ := List.mem_filter.mp ha
  have n := p _ mem (by simpa using kind)
  simp [slice,step,parStep,n]

theorem pres_par (h : sub Q R) (f : fresh R G) (p : noOld R lam)
    (hg : FH.GraphOk Q G) (rk : RankRule) :
    ((presG Q lam G).map (slice R)).sum = ((capsOf rk R G).map fun a => a.u.dpar).sum := by
  rw [presG,List.map_append,List.sum_append,wall_entries p,zero_add,node_entries h f,
    ← List.ofFn_eq_map,List.sum_ofFn,graph_par h hg,caps_par hg]

#print axioms pres_par
end FH.BP
