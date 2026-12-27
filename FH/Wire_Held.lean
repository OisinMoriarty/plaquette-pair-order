/-
A nonzero vertical charge has a retained primitive head. The condition
for the floor branch is only used at the right endpoint of a missing slab.
Null charges, including a nontrivial label with zero charge, require no
edge in the ordinary comparison graph.
-/
import FH.Wire_Cancel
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

abbrev charged (x : Sl d) (j : Fin J) := excess b (B.read x j) ≠ 0
def vcost (x : Sl d) (j : Fin J) := if B.charged x j then
  max 1 (Dfl b (B.read x j)).natAbs else 0

omit [NeZero J] in
theorem off_slab (h : (x,j) ∉ B.Z) (k : B.I) (hx : x ∈ B.X k) :
    B.ω.2 k ∉ slabS 1 j :=
  fun ht => h (B.cfg.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl ⟨k,hx,ht⟩⟩))

omit [NeZero J] in
theorem start_none (h : (x,j) ∉ B.Z) : B.held x (j:ℕ) = 0 := by
  have he : stt (Y:=Ysy b ε hor d) B.ω (j:ℕ) x = none := by
    by_contra ho
    apply h
    refine B.cfg.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ?_⟩)
    have hs : Set.Ioo ((j:ℕ):ℝ) ((j:ℕ)+1) ⊆ Fset 1 B.ω x j := by
      intro t ht
      have hm : t ∈ slabS 1 j := by
        simpa [slabS] using (show ((j:ℕ):ℝ) ≤ t ∧ t < (j:ℕ)+1 from ⟨ht.1.le,ht.2⟩)
      refine ⟨hm,?_⟩
      rw [← untouched B.cfg.2.1.2 (B.off_slab h) (by simp [slabS] : ((j:ℕ):ℝ) ∈ slabS 1 j) hm]
      exact ho
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  unfold held;rw [he];rfl

omit [NeZero J] in
theorem charged_mem (h : B.Regular) (hc : B.charged x j) : (x,j) ∈ B.Z := by
  by_contra ho
  apply hc
  rw [B.read_eq]
  split_ifs with hh
  · exact B.start_none ho
  have hf : B.χ = false := Bool.eq_false_iff.mpr hh
  have he := B.increment x j
  rw [B.start_none ho,sub_zero] at he
  rw [he]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs with ht
  · rcases lt_or_eq_of_le ht.2 with ht'|ht'
    · by_cases hx : x ∈ B.X k
      · exact (B.off_slab ho k hx (by simpa [slabS] using And.intro ht.1.le ht')).elim
      · exact B.off k x hx
    · exact h k (j.val+1) (by push_cast;exact ht') hf x
  · rfl

omit [NeZero J] in
theorem alive (hc : B.charged x j) : B.read x j ≠ none :=
  fun he => hc (by rw [he];rfl)

end Batch
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.Batch.charged_mem

