/-
Actual failed wires, with a station at each end, paid by their own heads.
-/
import FH.Wire_Held
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
namespace Batch
variable (B : Batch b ε hor d J)
variable {x : Sl d} {j : Fin J}

abbrev fullCost := (∑ k, B.fee k) + ∑ x : Sl d, ∑ j, B.vcost x j

theorem rises (h : B.Regular) (hc : B.charged x j) :
    MkB.ps x j ∈ B.G ∧ MkB.ps x (tj J ((j:ℕ)+1)) ∈ B.G := by
  have hm : ∀ m ∈ ({MkB.ps x j,MkB.ps x (tj J ((j:ℕ)+1))} : Finset (MkB d J)),
      m ∈ mkB b ε hor d J (B.ω,B.χ) := by
    intro m hm
    unfold mkB
    dsimp only
    refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨(x,j),Finset.mem_univ _,?_⟩))
    dsimp only
    have ho := B.alive hc
    unfold read rdt at ho
    rw [if_neg ho]
    exact Finset.mem_union.mpr (.inl hm)
  have hz := B.charged_mem h hc
  constructor
  · refine Finset.mem_filter.mpr ⟨hm _ (Finset.mem_insert_self ..),?_⟩
    have he := B.ps_cell (x:=x) (l:=(j:ℕ)) (.inr (by rwa [tj_id]))
    rwa [tj_id] at he
  · refine Finset.mem_filter.mpr ⟨hm _ (by simp),?_⟩
    exact B.ps_cell (.inl (by rwa [add_sub_cancel_right,tj_id]))

theorem step (h : B.Regular) (x : Sl d) (j : Fin J) :
    Route B.G ∅ (B.vertical x j) (B.vcost x j) := by
  by_cases hc : B.charged x j
  · obtain ⟨hp,hq⟩ := B.rises h hc
    rw [vcost,if_pos hc]
    exact route_one hp hq (.rise x j) (excess b (B.read x j)) (Finset.empty_subset _)
  · have he := not_not.mp hc
    simp only [vertical,he,map_zero,sub_zero,vcost,if_neg hc]
    exact zero_route _

theorem assemble (hD : D.Good) (h : B.Regular) :
    Route B.G (Finset.univ.biUnion B.U) (∑ k, B.value k) B.fullCost := by
  have hv : Route B.G ∅ (∑ x : Sl d, ∑ j, B.vertical x j)
      (∑ x : Sl d, ∑ j, B.vcost x j) :=
    route_cost fun x _ => route_cost fun j _ => B.step h x j
  refine ((B.all_letters hD).add hv).convert Finset.subset_union_left ?_ le_rfl
  rw [add_assoc,B.total_zero h,add_zero]

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.assemble

