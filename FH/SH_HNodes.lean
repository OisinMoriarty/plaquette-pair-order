/-
  An interior test reads the prescribed record solely through node count changes.
-/
import FH.SH_HDeep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}


theorem Inner.node_sum {x : Site} (h : Inner Q x κ) (G : Graph) :
    record x κ (nodes Q G) = ∑ i, ((G.node i).dn:ℝ) * lead x κ (G.node i) := by
  classical
  have hu (l : List (Fin G.N)) :
      record x κ (nodes Q G l) = (l.map fun i => ((G.node i).dn:ℝ) * lead x κ (G.node i)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have e : nodes Q G (i::l) = nodes Q G [i] ++ nodes Q G l := by
        unfold nodes
        rw [←List.filterMap_append,←List.filter_append,List.singleton_append]
      rw [e,List.map_cons,List.sum_cons,←ih,record,List.map_append,List.sum_append]
      refine congrArg (· + _) ?_
      by_cases hi : (G.node i).In Q
      · simp only [nodes,hi,decide_true,List.filter_cons_of_pos,List.filter_nil]
        cases he : G.node i with
        | station => rw [List.filterMap_cons_none (by simp [he,Node.timed?])];simp [Node.dn]
        | phys y u ac dc s b =>
          rw [List.filterMap_cons_some (b := ⟨u, [⟨y, ac, dc⟩], s != 0⟩) (by simp [he,Node.timed?])]
          simp only [List.filterMap_nil,List.map_cons,
            List.map_nil,List.sum_cons,List.sum_nil,add_zero,impact,FH.B.siteDn,Unit1.dn,
            mark_mul,Node.dn,lead,Node.site,Node.time]
          ring
      · have hn : lead x κ (G.node i) = 0 := by
          by_contra hn
          exact hi (h.detect hn).contains
        simp [nodes,hi,hn]
  rw [hu,←List.ofFn_eq_map,List.sum_ofFn]

theorem Inner.wall_sum {x : Site} (h : Inner Q x κ) (l : List Action)
    (hw : ∀ a ∈ l, ∃ f, faceDepth Q f a.u.x a.t ≤ 16) :
    record x κ (l.map fun a => ⟨a.t,[a.u],false⟩) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h₁ := ih fun b hb => hw b (List.mem_cons_of_mem _ hb)
    obtain ⟨f,hf⟩ := hw a List.mem_cons_self
    have h₂ : a.u.x = x → κ a.t = 0 := by
      intro hx
      by_contra hn
      rw [hx] at hf
      exact (h _ hn f).not_ge hf
    simp only [record,List.map_cons,List.sum_cons] at h₁ ⊢
    rw [h₁,add_zero]
    simp only [impact,FH.B.siteDn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    split
    · rename_i hx;rw [h₂ hx,mul_zero]
    · simp

theorem Inner.pres_sum {x : Site} (h : Inner H.Q x κ) (hw : Unrestricted 16 H.Q H.lam)
    (fl : FreeList) :
    record x κ (H.hist fl).pres = ∑ i, ((H.G.node i).dn:ℝ) * lead x κ (H.G.node i) := by
  change record x κ (presG H.Q H.lam H.G) = _
  rw [presG,record,List.map_append,List.sum_append,←record,←record,
    h.wall_sum _ (fun a ha => (hw a (List.mem_of_mem_filter ha)).2.2.2),zero_add]
  exact h.node_sum H.G

#print axioms Inner.pres_sum
end FH.QG.SH.MF.Tr
