/-
FH.E9_Cover. Integral bounds for finite covers and disjoint families.
-/
import FH.E9_Greedy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}
variable {N : ℕ} {D₀ : ℝ} {o : Fin N → V} {B₀ : Fin N → ℝ}
variable {r₁ r₂ : Fin N → ℝ} {I I' : Finset (Fin N)} {a₁ a₂ : ℝ}

theorem set_split (a : IntegrableOn f U) (m : MeasurableSet W) (w : W ⊆ U) :
    (∫ y in U, f y) = (∫ y in U \ W, f y) + (∫ y in W, f y) := by
  rw [←setIntegral_union Set.disjoint_sdiff_left m (a.mono_set (show U \ W ⊆ U from fun _ h => h.1))
    (a.mono_set w),Set.diff_union_of_subset w]

theorem positive_union (a : IntegrableOn f U) (b : IntegrableOn f W)
    (m : MeasurableSet W) (h : ∀ y, 0 ≤ f y) :
    (∫ y in U ∪ W, f y) ≤ (∫ y in U, f y) + ∫ y in W, f y := by
  rw [set_split (a.union b) m Set.subset_union_right]
  exact add_le_add (setIntegral_mono_set a (Eventually.of_forall h)
    (show (U ∪ W) \ W ⊆ U from fun _ p => p.1.resolve_right p.2).eventuallyLE) le_rfl

theorem cubes_insert (o : Fin N → V) (r : Fin N → ℝ) (I : Finset (Fin N)) (i : Fin N) :
    cubes o r (insert i I) = Qs (r i) (o i) ∪ cubes o r I := by
  ext y; simp [cube_mem]

theorem upper_sum (a : ∀ i ∈ I, IntegrableOn f (Qs (r₁ i) (o i))) (h : ∀ y, 0 ≤ f y) :
    IntegrableOn f (cubes o r₁ I) ∧
    (∫ y in cubes o r₁ I, f y) ≤ ∑ i ∈ I, ∫ y in Qs (r₁ i) (o i), f y := by
  induction I using Finset.induction_on with
  | empty => simp [cubes]
  | @insert i I e ih =>
    have g := a i (Finset.mem_insert_self i I)
    obtain ⟨j,k⟩ := ih (fun l hl => a l (Finset.mem_insert_of_mem hl))
    rw [cubes_insert,Finset.sum_insert e]
    exact ⟨g.union j,(positive_union g j (cube_meas _ _ _) h).trans (add_le_add le_rfl k)⟩

theorem cover_le (a : ∀ i ∈ I, IntegrableOn f (Qs (r₁ i) (o i)))
    (h : ∀ y, 0 ≤ f y) (e : U ⊆ cubes o r₁ I) :
    (∫ y in U, f y) ≤ ∑ i ∈ I, ∫ y in Qs (r₁ i) (o i), f y := by
  obtain ⟨j,k⟩ := upper_sum a h
  exact (setIntegral_mono_set j (Eventually.of_forall h) e.eventuallyLE).trans k

theorem disjoint_le (a : IntegrableOn f U) (h : ∀ y, 0 ≤ f y)
    (d : (I : Set (Fin N)).PairwiseDisjoint (fun i => Qs (r₁ i) (o i)))
    (e : cubes o r₁ I ⊆ U) :
    (∑ i ∈ I, ∫ y in Qs (r₁ i) (o i), f y) ≤ ∫ y in U, f y := by
  have i : ∀ i ∈ I, IntegrableOn f (Qs (r₁ i) (o i)) :=
    fun i hi => a.mono_set (fun _ hy => e (cube_mem.mpr ⟨i,hi,hy⟩))
  rw [←integral_biUnion_finset I (fun _ _ => meas_Qs _ _) d i]
  exact setIntegral_mono_set a (Eventually.of_forall h) e.eventuallyLE

#print axioms cover_le
#print axioms disjoint_le
end FHE.Interior
