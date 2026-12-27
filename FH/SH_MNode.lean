/-
  A cut retains the original graph. Every site reads its full list of prescribed graph actions inside the smaller time window.
-/
import FH.SH_MIntegral
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Sh FH.HX.Cu FH.R4
local notation "er" => ENNReal.ofReal

variable {Q B : Box} {G : Graph} {x : Site}

open Classical in
def nodes (Q : Box) (G : Graph) (I : List (Fin G.N) := List.finRange G.N) :=
  (I.filter fun v => decide ((G.node v).In Q)).filterMap fun v => (G.node v).timed?

theorem node_in {I : List (Fin G.N)} {a : Timed} (h : a ∈ nodes Q G I) :
    ∃ v, (G.node v).In Q ∧ a.t = (G.node v).time ∧ ∀ u ∈ a.us, u.x = (G.node v).site := by
  classical
  obtain ⟨v,hv,ha⟩ := List.mem_filterMap.1 h
  refine ⟨v,of_decide_eq_true (List.mem_filter.1 hv).2,?_⟩
  cases h' : G.node v with
  | station => simp [h',Node.timed?] at ha
  | phys =>
    rw [h',Node.timed?,Option.some.injEq] at ha
    subst a
    exact ⟨rfl,fun u hu => by rw [List.mem_singleton.1 hu];rfl⟩

theorem node_t {a : Timed} (h : a ∈ nodes Q G) : Q.t0 < a.t ∧ a.t < Q.t1 := by
  obtain ⟨v,hv,he,-⟩ := node_in h
  rw [he];exact hv.2

theorem node_o {a : Timed} (h : a ∈ nodes Q G) : ∀ u ∈ a.us, u.x ∈ Q.sites := by
  obtain ⟨v,hv,-,hu⟩ := node_in h
  exact fun u h => (hu u h).symm ▸ hv.1

theorem node_mono (h : B.sites ⊆ Q.sites ∧ Q.t0 ≤ B.t0 ∧ B.t1 ≤ Q.t1)
    {v : Node} (hv : v.In B) : v.In Q :=
  ⟨h.1 hv.1,h.2.1.trans_lt hv.2.1,hv.2.2.trans_le h.2.2⟩

theorem node_site (hx : x ∈ B.sites)
    (h : B.sites ⊆ Q.sites ∧ Q.t0 ≤ B.t0 ∧ B.t1 ≤ Q.t1)
    (I : List (Fin G.N)) : alx x (nodes B G I) =
      (alx x (nodes Q G I)).filter fun q => decide (B.t0 < q.1 ∧ q.1 < B.t1) := by
  classical
  induction I with
  | nil => rfl
  | cons v I ih =>
    have e (D : Box) : nodes D G (v::I) = nodes D G [v] ++ nodes D G I := by
      unfold nodes
      rw [← List.filterMap_append,← List.filter_append,List.singleton_append]
    rw [e,e,alx_append,alx_append,List.filter_append,ih]
    congr 1
    by_cases hb : (G.node v).In B
    · have hq := node_mono h hb
      have eq : nodes B G [v] = nodes Q G [v] := by simp [nodes,hb,hq]
      rw [← eq]
      symm
      refine List.filter_eq_self.2 fun q hq => ?_
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
      obtain ⟨w,hw,ha,-⟩ := node_in (List.mem_of_mem_filter ha)
      exact decide_eq_true_iff.2 (by dsimp only; rw [ha];exact hw.2)
    · have hn : nodes B G [v] = [] := by simp [nodes,hb]
      rw [hn]
      symm
      refine List.filter_eq_nil_iff.2 fun q hq => ?_
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
      obtain ⟨ha,hu⟩ := List.mem_filter.1 ha
      obtain ⟨u,hu,ex⟩ := of_decide_eq_true hu
      obtain ⟨w,hw,he⟩ := List.mem_filterMap.1 ha
      have hwv := List.mem_singleton.1 (List.mem_of_mem_filter hw)
      subst w
      intro ht
      apply hb
      cases hp : G.node v with
      | station => simp [hp,Node.timed?] at he
      | phys =>
        rw [hp,Node.timed?,Option.some.injEq] at he
        subst a
        rw [List.mem_singleton.1 hu] at ex
        exact ⟨by rw [← ex] at hx;exact hx,of_decide_eq_true ht⟩

#print axioms node_in
#print axioms node_site
end FH.QG.SH.MF
