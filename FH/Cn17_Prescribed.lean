/-
FH.Cn17_Prescribed. Prescribed current on the inner box is exactly the signed cap total, with no surviving contribution from the original wall.
-/
import FH.Cn17_Graph
import FH.Cn17_Prefix
import FH.BP_Prescribed
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {lam : Record}

theorem node_dn (h : sub Q R) (f : fresh R G) (l : List (Fin G.N)) :
    (((l.filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?).map (cutDn R)).sum =
      (l.map fun v => if (G.node v).In R then (G.node v).dn else 0).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases hi : (G.node i).In Q
    · rw [List.filter_cons_of_pos (by simpa using hi)]
      cases e : G.node i with
      | station x j =>
        rw [List.filterMap_cons_none (by simp [e,Node.timed?]),ih]
        simp [Node.dn]
      | phys x u a a' s b =>
        have t := f i
        simp only [e,Node.time] at t
        rw [List.filterMap_cons_some (b:=⟨u,[⟨x,a,a'⟩],s != 0⟩) (by simp [e,Node.timed?]),
          List.map_cons,List.sum_cons,ih]
        have k : u ≤ R.t1 ↔ u < R.t1 := (le_iff_lt_or_eq).trans (or_iff_left t)
        by_cases hx : x ∈ R.sites <;>
          simp [cutDn,deltaDn,siteDn,Node.In,Node.site,Node.time,Node.dn,k,hx,Unit1.dn]
    · have m : ¬ (G.node i).In R := fun w => hi (h _ w)
      rw [List.filter_cons_of_neg (by simpa using hi),ih,if_neg m,zero_add]

def NoWall (R : Box) (lam : Record) : Prop :=
  ∀ a ∈ lam.acts, a.kind ≠ .cap → R.t0 < a.t ∧ a.t ≤ R.t1 → a.u.x ∉ R.sites

theorem wall_dn (p : NoWall R lam) :
    (((lam.acts.filter fun a => a.kind ≠ .cap).map fun a =>
      (⟨a.t,[a.u],false⟩ : Timed)).map (cutDn R)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem,kind⟩ := List.mem_filter.mp ha
  by_cases tm : R.t0 < a.t ∧ a.t ≤ R.t1
  · have n := p _ mem (by simpa using kind) tm
    simp [cutDn,deltaDn,siteDn,n]
  simp [cutDn,tm]

theorem pres_dn (h : sub Q R) (f : fresh R G) (p : NoWall R lam)
    (hg : FH.GraphOk Q G) (ns : nSrc Q G = 0) (rk : RankRule) :
    ((presG Q lam G).map (cutDn R)).sum = ((capsOf rk R G).map fun a => a.u.dn).sum := by
  rw [presG,List.map_append,List.sum_append,wall_dn p,zero_add,node_dn h f,
    ← List.ofFn_eq_map,List.sum_ofFn,graph_dn h hg ns,caps_dn hg]

theorem wall_par (p : NoWall R lam) :
    (((lam.acts.filter fun a => a.kind ≠ .cap).map fun a =>
      (⟨a.t,[a.u],false⟩ : Timed)).map (slice R)).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem,kind⟩ := List.mem_filter.mp ha
  by_cases tm : R.t0 < a.t ∧ a.t ≤ R.t1
  · have n := p _ mem (by simpa using kind) tm
    simp [slice,step,parStep,n]
  simp [slice,tm]

theorem noWall_par (h : sub Q R) (f : fresh R G) (p : NoWall R lam)
    (hg : FH.GraphOk Q G) (rk : RankRule) :
    ((presG Q lam G).map (slice R)).sum = ((capsOf rk R G).map fun a => a.u.dpar).sum := by
  rw [presG,List.map_append,List.sum_append,wall_par p,zero_add,node_entries h f,
    ← List.ofFn_eq_map,List.sum_ofFn,graph_par h hg,caps_par hg]

#print axioms pres_dn
#print axioms noWall_par
end FH.E17
