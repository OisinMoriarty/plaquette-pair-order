/-
  Selection on the exact finite index set of D.17. Every cell incurs one charge.
-/
import FH.SH_VOver
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {Λ ε ε₁ : ℝ} {n N : ℕ}
variable {g : K3 → FH.Face → ℝ} {b pay : K3 → ℝ} {v : Fin N → V}

def Good (n : ℕ) (g : K3 → FH.Face → ℝ) (k : K3) (v : V) (ε : ℝ) : Prop :=
  (2 ≤ k.1 ∧ k.1 + 3 ≤ 2 ^ n) ∧ (2 ≤ k.2.1 ∧ k.2.1 + 3 ≤ 2 ^ n) ∧
  (2 ≤ k.2.2 ∧ k.2.2 + 3 ≤ 2 ^ n) ∧ ∀ f, |g k f - f.dot v| ≤ ε / 4

def Rated (q : V → ℝ) (Λ ε ε₁ : ℝ) (n : ℕ) (g : K3 → FH.Face → ℝ)
    (b pay : K3 → ℝ) (v : Fin N → V) (k : K3) : Prop :=
  (∃ i, Good n g k (v i) ε ∧ (qstar q (v i) + ε₁) / 8 ^ n ≤ pay k) ∨
  Λ * (b k ^ 2 / 8 ^ n) ≤ pay k

theorem select [Nonempty (Fin N)]
    (h : ∀ k : Cx n, Rated q Λ ε ε₁ n g b pay v (key k)) :
    ∃ K : Finset K3, ∃ kE : K3 → Fin N, ExpCubes n g v ε K kE ∧
      ∑ k ∈ K, (qstar q (v (kE k)) + ε₁) / 8 ^ n +
        Λ * ∑ k ∈ cubes n \ K, b k ^ 2 / 8 ^ n ≤ ∑ k ∈ cubes n, pay k := by
  classical
  let ok := fun k i => Good n g k (v i) ε ∧ (qstar q (v i) + ε₁) / 8 ^ n ≤ pay k
  let K := (cubes n).filter fun k => ∃ i, ok k i
  have sub : K ⊆ cubes n := Finset.filter_subset _ _
  have ho : ∀ k ∈ K, ∃ i, ok k i := fun _ hk => (Finset.mem_filter.1 hk).2
  choose! kE hk using ho
  refine ⟨K,kE,fun k ht => ⟨sub ht,(hk k ht).1⟩,?_⟩
  rw [← Finset.sum_sdiff sub,add_comm,Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun k h' => ?_) (Finset.sum_le_sum fun k ht => (hk k ht).2)
  obtain ⟨hm,hs⟩ := Finset.mem_sdiff.1 h'
  obtain ⟨i,rfl⟩ := key_surj hm
  exact (h i).resolve_left fun hi => hs (Finset.mem_filter.2 ⟨hm,hi⟩)

#print axioms select
end FH.QG.SH.VF
