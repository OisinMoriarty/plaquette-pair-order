/-
FH.W8_Diff. Removing at most two time units at each end can
affect only terms touching a uniformly bounded number of layers.
-/
import FH.W8_Time
import FH.HX_WO
import FH.DR_NeedD
noncomputable section
namespace FH.W8
open FH
variable {R W : Box}

def fringe (R W : Box) : Finset Cell :=
  R.sites ×ˢ (Finset.Icc ⌊W.t0⌋ (⌊W.t0⌋+2) ∪ Finset.Icc (⌊W.t1⌋-2) ⌊W.t1⌋)

theorem fringe_bound (R W : Box) : (fringe R W).card ≤ 6 * R.sites.card := by
  have u := Finset.card_union_le (Finset.Icc ⌊W.t0⌋ (⌊W.t0⌋+2)) (Finset.Icc (⌊W.t1⌋-2) ⌊W.t1⌋)
  rw [Int.card_Icc, Int.card_Icc] at u
  rw [fringe,Finset.card_product,mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Thin.inside (h : Thin R W) {X : Finset Cell} (i : R.inside X) : W.inside X := by
  intro z hz
  have a := i z hz
  exact ⟨h.sites ▸ a.1, a.2.trans (Set.Icc_subset_Icc h.lo h.hi)⟩

theorem floor2 {a b : ℝ} (h : a ≤ b+2) : ⌊a⌋ ≤ ⌊b⌋+2 := by
  have u := Int.floor_mono h
  simpa using u

theorem collision (h : Thin R W) {X : Finset Cell} (i : W.inside X) (r : ¬ R.inside X) :
    ∃ z ∈ fringe R W, z ∈ X := by
  classical
  by_contra f
  apply r
  intro z hz
  have a := i z hz
  refine ⟨h.sites.symm ▸ a.1, ?_⟩
  intro t ht
  have u := a.2 ht
  have eq : z.2 = ⌊t⌋ := (Int.floor_eq_iff.mpr ht).symm
  by_contra bad
  apply f
  refine ⟨z, Finset.mem_product.mpr ⟨h.sites.symm ▸ a.1, ?_⟩, hz⟩
  rw [eq, Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc]
  simp only [Set.mem_Icc,not_and_or,not_le] at bad
  rcases bad with l|l
  · exact Or.inl ⟨Int.floor_mono u.1, floor2 (l.le.trans h.left)⟩
  · have z := floor2 (h.right.trans (add_le_add_right l.le _))
    exact Or.inr ⟨by omega, Int.floor_mono u.2⟩

#print axioms collision
end FH.W8
