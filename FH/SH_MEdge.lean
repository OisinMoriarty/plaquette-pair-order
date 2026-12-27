/-
  No duplication of a full edge or an interior source at a seam. Dropped edge displacements are absorbed in their own charges.
-/
import FH.SH_MShare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}


theorem node_unique (D : Dv I B Q S) {z : Node}
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (h : z.In (B i)) (h' : z.In (B j)) : i = j :=
  D.dis i hi j hj z.site z.time h.1 h.2 h'.1 h'.2

open Classical in
theorem src_sum (D : Dv I B Q S) (G : Graph) :
    ∑ i ∈ I, nSrc (B i) G ≤ nSrc Q G := by
  let U (R : Box) := Finset.univ.filter fun v => (G.node v).In R ∧ (G.node v).src ≠ 0
  have hd : (I : Set ι).PairwiseDisjoint fun i => U (B i) := by
    intro i hi j hj hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne ?_
    exact node_unique D hi hj (z:=G.node v)
      (Finset.mem_filter.1 hv).2.1 (Finset.mem_filter.1 hv').2.1
  change ∑ i ∈ I, (U (B i)).card ≤ (U Q).card
  rw [← Finset.card_biUnion hd]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨hu,h,hs⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨hu,node_mono (D.sub i hi) h,hs⟩

open Classical in
def net (Q : Box) (G : Graph) (r : Fin G.E → ℝ) :=
  ∑ e, if Full Q G e then r e - (G.edge e).charge else 0

open Classical in
theorem net_sum (D : Dv I B Q S) {r : Fin G.E → ℝ}
    (hr : ∀ e, Full Q G e → r e ≤ (G.edge e).charge) :
    net Q G r ≤ ∑ i ∈ I, net (B i) G r := by
  unfold net
  rw [Finset.sum_comm (s:=I)]
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hex : ∃ i ∈ I, Full (B i) G e
  · obtain ⟨i,hi,hh⟩ := hex
    have hq : Full Q G e := ⟨node_mono (D.sub i hi) hh.1,node_mono (D.sub i hi) hh.2⟩
    rw [Finset.sum_eq_single_of_mem i hi,if_pos hh,if_pos hq]
    intro j hj hji
    exact if_neg fun h => hji (node_unique D hj hi h.1 hh.1)
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    split_ifs with h
    · exact sub_nonpos.2 (hr e h)
    · exact le_rfl

#print axioms src_sum
#print axioms net_sum
end FH.QG.SH.MF
