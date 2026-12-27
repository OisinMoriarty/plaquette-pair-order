/-
FH.E9_Greedy. Finite disjoint selection of cubes by decreasing radius.
-/
import FH.E9_Packed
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

def cubes (o : Fin N → V) (r : Fin N → ℝ) (I : Finset (Fin N)) :=
  ⋃ i ∈ I, Qs (r i) (o i)

theorem cube_mem :
    y ∈ cubes o r₁ I ↔ ∃ i ∈ I, y ∈ Qs (r₁ i) (o i) := by simp [cubes]

theorem cube_meas (o : Fin N → V) (r : Fin N → ℝ) (I : Finset (Fin N)) :
    MeasurableSet (cubes o r I) :=
  (isOpen_biUnion fun _ _ => open_box _ _).measurableSet

theorem cube_sub (h : ∀ i ∈ I, Qs (r₁ i) (o i) ⊆ U) : cubes o r₁ I ⊆ U := by
  intro y hy
  obtain ⟨i,w,a⟩ := cube_mem.mp hy
  exact h i w a

theorem cubes_mono (h : ∀ i, r₁ i ≤ r₂ i) (a : I ⊆ I') (o : Fin N → V) :
    cubes o r₁ I ⊆ cubes o r₂ I' := cube_sub fun i hi _ hy =>
  cube_mem.mpr ⟨i,a hi,box_sub (h _) _ hy⟩

theorem greedy (o : Fin N → V) (h : ∀ i, 0 < r₁ i) (I : Finset (Fin N)) :
    ∃ D ⊆ I, (D : Set (Fin N)).PairwiseDisjoint (fun i => Qs (r₁ i) (o i)) ∧
      cubes o r₁ I ⊆ cubes o (fun i => 4*r₁ i) D := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases b : I.Nonempty
    · obtain ⟨i,hi,m⟩ := Finset.exists_max_image I r₁ b
      let S := fun j => Qs (r₁ j) (o j)
      let J := I.filter fun j => Disjoint (S i) (S j)
      have p : J ⊂ I := Finset.filter_ssubset.mpr ⟨i,hi,by
        intro z
        have t : o i ∈ S i := box_mem.mpr (by rw [dist_self];exact h i)
        exact Set.disjoint_left.mp z t t⟩
      obtain ⟨D,k,d,a⟩ := ih J p
      have t : ∀ j ∈ D, Disjoint (S i) (S j) := fun j hj => (Finset.mem_filter.mp (k hj)).2
      refine ⟨insert i D,Finset.insert_subset hi (k.trans p.1),?_,?_⟩
      · intro j hj l hl e
        rcases Finset.mem_insert.mp hj with rfl|w
        · rcases Finset.mem_insert.mp hl with rfl|v
          · exact (e rfl).elim
          · exact t l v
        · rcases Finset.mem_insert.mp hl with rfl|v
          · exact (t j w).symm
          · exact d w v e
      · apply cube_sub
        intro j hj y hy
        by_cases z : Disjoint (S i) (S j)
        · exact cubes_mono (fun _ => le_rfl) (Finset.subset_insert i D) o
            (a (cube_mem.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,z⟩,hy⟩))
        · have v : dist (o i) (o j) < r₁ i + r₁ j := by
            by_contra! q
            apply z
            unfold S
            rw [box_ball,box_ball]
            exact Metric.ball_disjoint_ball q
          refine cube_mem.mpr ⟨i,Finset.mem_insert_self i D,box_mem.mpr ?_⟩
          linarith only [v,m j hj,box_mem.mp hy,dist_triangle_right y (o i) (o j),h i]
    · rw [Finset.not_nonempty_iff_eq_empty.mp b]
      refine ⟨∅,by simp,by simp,?_⟩
      simp [cubes]

#print axioms greedy
end FHE.Interior
