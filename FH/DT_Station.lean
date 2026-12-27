/-
Conservation for the four vertices and three original edges of each distinguished interior move.
-/
import FH.DT_Path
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

theorem node_inside (he : ∀ i, Interior Q (ts i) (ev i)) (v : Fin (n*2)) :
    ((inserted ts ev Λ).node (Fin.castAdd (n*2) v)).In Q := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (idx n).surjective v
  change (node ts ev (phys i b)).In Q
  rw [node_phys]
  exact (he i).nodeIn b

theorem incidence (v : V n) :
    ∃ e, ((inserted ts ev Λ).edge e).tl = v ∨ ((inserted ts ev Λ).edge e).hd = v := by
  obtain ⟨i,b,rfl|rfl⟩ := vertex v
  · cases b
    · exact ⟨l i,Or.inl (by rw [edge_l]; rfl)⟩
    · exact ⟨r i,Or.inr (by rw [edge_r]; rfl)⟩
  · cases b
    · exact ⟨l i,Or.inr (by rw [edge_l]; rfl)⟩
    · exact ⟨r i,Or.inl (by rw [edge_r]; rfl)⟩

theorem rule (he : ∀ i, Interior Q (ts i) (ev i)) (v : V n) :
    LocalRule (inserted ts ev Λ) v := by
  have z (p : ZMod 2) : p+p=0 := by revert p; decide
  have d {i j : Fin n} {a b : Bool} : stat i a ≠ phys j b := diff.symm
  obtain ⟨i,b,rfl|rfl⟩ := vertex v
  all_goals
    cases b
    all_goals
      simp only [LocalRule,inserted,Fin.sum_univ_add,Fin.append_left,Fin.append_right,link,
        phys_inj,stat_inj,diff,d,Bool.false_eq_true,Bool.true_eq_false,and_false,and_true,
        if_false,zero_add,add_zero,Finset.sum_const_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,sub_self,sub_zero,zero_sub,node_phys,node_stat,z]
  · simp [num,parityE,nd,Node.dn,Node.src,Node.dpar]
  · rw [show (nd (ts i) (pair (ev i) true)).src = 0 from rfl,sub_zero]
    exact (he i).rule
  all_goals simp [Node.dn,Node.src,Node.dpar]

theorem kind (he : ∀ i, Interior Q (ts i) (ev i)) (e : E n) :
    EdgeKind ((inserted ts ev Λ).edge e).tl₀ ((inserted ts ev Λ).edge e).hd₀ := by
  obtain ⟨i,rfl|rfl|rfl⟩ := edges e
  · simp only [edge_l,link,node_stat,node_phys]
    exact Or.inr (Or.inr ⟨rfl,Or.inr (Or.inl rfl)⟩)
  · simp only [edge_c,link,node_stat]
    exact Or.inl ⟨(he i).adj,rfl,⌊ts i⌋,rfl⟩
  · simp only [edge_r,link,node_stat,node_phys]
    exact Or.inr (Or.inr ⟨rfl,Or.inl (Or.inl rfl)⟩)

theorem price_edge (e : E n) : ((inserted ts ev Λ).edge e).charge = Λ := by
  obtain ⟨i,rfl|rfl|rfl⟩ := edges e <;> simp only [edge_l,edge_c,edge_r,link]

theorem node_free (v : V n) : (node ts ev v).src = 0 ∧
    ∀ x u a a' s j, node ts ev v ≠ .phys x u a a' s (some j) := by
  obtain ⟨i,b,rfl|rfl⟩ := vertex v <;> simp [node_phys,node_stat,nd,Node.src]
end Charge
end FH.DT
#print axioms FH.DT.Charge.rule
#print axioms FH.DT.Charge.kind
