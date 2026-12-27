/-
Every retained edge column is covered by a retained head. If a vertical
step's central cell is filtered out, a vertex in a neighbouring slab
supplies a head. The argument includes vertices at exactly integral times.
-/
import FH.Marks_Cells
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6 Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}


def kept (b : SBas D) (ε : ℝ) (hor : Bool) (Z : Finset (Sl d × Fin J)) (ω : (Ysy b ε hor d).Ω)
    (χ : Bool) : Finset (MkB d J) :=
  (mkB b ε hor d J (ω,χ)).filter fun z => z.cell ∈ SZr d J Z

def heads (G : Finset (MkB d J)) : Finset (MkB d J) :=
  G.filter fun z => z.head = true

theorem spoke_head (hc : cfg b ε hor d J Z ω)
    (k : Fin ω.1.1) {x : Sl d} (hx : x ∈ (Ysy b ε hor d).X (ω.1.2.1 k).1) (χ : Bool) :
    MkB.ed (cellR (x,ω.2 k)) (3*k,x,0) true ∈ heads (kept b ε hor Z ω χ) := by
  have ht : 0 < ω.2 k ∧ ω.2 k < J := hc.2.1.1 k
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · unfold mkB
    dsimp only
    refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,?_⟩))
    rw [dif_pos ht]
    refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr ?_)))))⟩
    exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_range.mpr (by omega),Finset.mem_insert_self ..⟩
  · refine cell_SZ (x:=x) ht.1 ht.2 (fun j hj => ?_)
    exact hc.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨k,hx,hj⟩⟩)

theorem vertical_head {x : Sl d} {j : Fin J} (hz : (x,j) ∈ Z)
    (ho : stt (Y:=(Ysy b ε hor d)) ω (rdt J χ j) x ≠ none) :
    MkB.ed ((x,j),none) (2,x,0) true ∈ heads (kept b ε hor Z ω χ) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · unfold mkB
    dsimp only
    refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨(x,j),Finset.mem_univ _,?_⟩))
    dsimp only
    change stt (Y:=(Ysy b ε hor d)) ω (if χ then ((j:ℕ):ℝ) else ((((j:ℕ)+1)%J:ℕ):ℝ)) x ≠ none at ho
    rw [if_neg ho]
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨0,Finset.mem_range.mpr (by omega),Finset.mem_insert_self ..⟩))
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact hz

omit [NeZero d] in
theorem read_vertex (hc : cfg b ε hor d J Z ω) {x : Sl d} {j : Fin J}
    (ho : stt (Y:=(Ysy b ε hor d)) ω (rdt J χ j) x ≠ none) :
    (x,j) ∈ Z ∨ ∃ k : Fin ω.1.1, x ∈ (Ysy b ε hor d).X (ω.1.2.1 k).1 ∧
      ((j:ℕ):ℤ) ≤ ⌊ω.2 k⌋ ∧ ⌊ω.2 k⌋ ≤ (j:ℕ) + 1 := by
  by_cases h : ∃ k : Fin ω.1.1, x ∈ (Ysy b ε hor d).X (ω.1.2.1 k).1 ∧
      (if χ then ⌊ω.2 k⌋ = (j:ℕ) else ⌈ω.2 k⌉ = (j:ℕ) + 1)
  · obtain ⟨k,hk,ht⟩ := h
    refine .inr ⟨k,hk,?_⟩
    have hl := level true (ω.2 k)
    simp only [lvl,if_true] at hl
    split_ifs at ht <;> constructor <;> linarith [hl.1,hl.2]
  left
  refine hc.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ?_⟩)
  have hsub : Set.Ioo ((j:ℕ):ℝ) ((j:ℕ)+1) ⊆ Fset 1 ω x j := by
    intro t ht
    refine ⟨by simpa [slabS] using (show ((j:ℕ):ℝ) ≤ t ∧ t < (j:ℕ) + 1 from ⟨ht.1.le,ht.2⟩),?_⟩
    rw [← lev_const hc.1 hc.2.1 χ x j (fun k hx hk => h ⟨k,hx,hk⟩) ht.1 ht.2]
    exact ho
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.spoke_head
#print axioms FH.RiskH.Prim.vertical_head
#print axioms FH.RiskH.Prim.read_vertex

