/-
FH.E9_Trace. Trace of the square is nonnegative, including the singular case. No inverse Hessian or spectral theorem is used.
-/
import FH.E9_Peel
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
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ}

def mu (B : Tensor) := ∑ i, ∑ j, B i j * B j i

set_option maxHeartbeats 500000 in
theorem trim_trace (B : Tensor) (k : ℝ) (a b : V) :
    mu B = mu (trim B k a b) + 2*k*dot (mv (trim B k a b) a) b + k^2*(dot b a)^2 := by
  rw [trim_mv,dot_sub_left,dot_smul_left]
  simp only [mu,trim,dot,mv,Fin.sum_univ_three,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Compatible.peel_le (h : Compatible D B) (d : SelfAdj D) (e : mv B v ≠ 0) :
    mu (peel D B v) ≤ mu B := by
  let k := (dot (mv B v) (mv D v))⁻¹
  have b := h.peeled d e
  have hk : 0 < k := inv_pos.mpr (h.nz e)
  have q := trim_trace B k (mv B v) (mv D (mv B v))
  refine le_trans ?_ (le_of_eq q.symm)
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ 2*k) (b.nn (mv B v)))).trans
      (le_add_of_nonneg_right (by positivity))

theorem Compatible.compress (d : SelfAdj D) (h : Compatible D B) (I : Finset (Fin 3)) :
    ∃ C : Tensor, Compatible D C ∧ mu C ≤ mu B ∧ ∀ i ∈ I, mv C (basis i) = 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨B,h,le_rfl,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨C,b,c,z⟩ := ih
    by_cases e : mv C (basis i) = 0
    · refine ⟨C,b,c,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|k
      · exact e
      · exact z _ k
    · refine ⟨peel D C (basis i),b.peeled d e,(b.peel_le d e).trans c,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|k
      · exact b.kills d e
      · exact b.keeps d _ _ (z j k)

theorem mu_nn (d : SelfAdj D) (h : Compatible D B) : 0 ≤ mu B := by
  obtain ⟨C,_,e,z⟩ := h.compress d Finset.univ
  have u : ∀ i j, C i j = 0 := by
    intro i j
    rw [←mv_basis C j i,z j (Finset.mem_univ _)]
    rfl
  simpa only [mu,u,zero_mul,Finset.sum_const_zero] using e

theorem self_of_sym (k : ∀ i j, D i j = D j i) : SelfAdj D := by
  intro v w
  have b := k 1 0
  have c := k 2 0
  have e := k 2 1
  simp only [dot,mv,Fin.sum_univ_three,b,c,e]
  ring

#print axioms mu_nn
end FHE.Interior
