/-
The exact head budget of one primitive. Each horizontal copy is paid
at the first site of the actual letter support. Unit and wire copies
are paid individually at their original coarse cells.
-/
import FH.Wire_Rise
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

abbrev first (k : B.I) : Sl d := (B.X k).min' (B.connected k).1

abbrev spoke (k : B.I) (x : Sl d) (l : ℕ) : MkB d J :=
  .ed (cellR (x,B.ω.2 k)) (3*k.val,x,l) true

abbrev acrossHead (k : B.I) (l : ℕ) : MkB d J :=
  .ed ((B.first k,tj J (lvl B.χ (B.ω.2 k)-1)),some 2) (3*k.val+1,B.first k,l) true

abbrev upHead (x : Sl d) (j : Fin J) (l : ℕ) : MkB d J :=
  .ed ((x,j),none) (2,x,l) true

theorem pay_spoke (k : B.I) (hx : x ∈ B.X k) {l : ℕ} (hl : l < B.S k x) :
    B.spoke k x l ∈ B.H := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,B.unit_cell k hx⟩,rfl⟩
  unfold mkB
  dsimp only
  refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,?_⟩))
  rw [dif_pos (B.t k).2]
  refine Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr ?_)))))⟩
  exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_range.mpr hl,Finset.mem_insert_self ..⟩

theorem pay_across (k : B.I) {l : ℕ} (hl : l < B.R k) : B.acrossHead k l ∈ B.H := by
  have hx : B.first k ∈ B.X k := Finset.min'_mem _ _
  have hm : ∀ x' ∈ B.X k, B.first k ≤ x' := fun x' h => Finset.min'_le _ _ h
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · unfold mkB
    dsimp only
    refine Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,?_⟩))
    rw [dif_pos (B.t k).2]
    refine Finset.mem_biUnion.mpr ⟨B.first k,hx,Finset.mem_union.mpr (.inl
      (Finset.mem_union.mpr (.inr ?_)))⟩
    rw [if_pos hm]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr hl,rfl⟩
  · have hh := B.anchor_cell k hx
    rw [lev,station] at hh
    exact hh

theorem pay_rise (h : B.Regular) {l : ℕ} (hl : l < B.vcost x j) : upHead x j l ∈ B.H := by
  have hc : B.charged x j := by
    by_contra ho
    rw [vcost,if_neg (show ¬ B.charged x j from fun h => h ho)] at hl
    exact Nat.not_lt_zero _ hl
  rw [vcost,if_pos hc] at hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · unfold mkB
    dsimp only
    refine Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨(x,j),Finset.mem_univ _,?_⟩))
    dsimp only
    have ho := B.alive hc
    unfold read rdt at ho
    rw [if_neg ho]
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨l,Finset.mem_range.mpr hl,Finset.mem_insert_self ..⟩))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,B.charged_mem h hc⟩

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.pay_across

