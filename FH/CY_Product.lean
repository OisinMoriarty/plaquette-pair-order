/-
A relative estimate for clusters, without division by any coefficient allowance.
-/
import FH.CY_Index
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable {u : Pass D g δ B R c₀ ε W j y U V F F'}
  {θ : L.Θ} {θ' : L'.Θ}

theorem change_product {ι : Type} {f h : ι → ℂ} {A : ι → ℝ} {m : ι → ℕ}
    (s : Finset ι) (k : ∀ i, ‖f i‖ ≤ A i) (l : ∀ i, ‖h i‖ ≤ A i)
    (d : ∀ i, ‖f i - h i‖ ≤ A i * (m i * δ)) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, h i‖ ≤ (∏ i ∈ s, A i) * ((∑ i ∈ s, m i : ℕ) * δ) := by
  have p : ∀ i, 0 ≤ A i := fun i => (norm_nonneg _).trans (k i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,
      Nat.cast_add]
    let F := ∏ j ∈ s, f j
    let H := ∏ j ∈ s, h j
    let T := ∏ j ∈ s, A j
    let N : ℝ := ↑(∑ j ∈ s, m j)
    have b : ‖H‖ ≤ T := by
      unfold H T;rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => l j
    calc
      ‖f i * F - h i * H‖ = ‖f i*(F-H)+(f i-h i)*H‖ := by ring_nf
      _ ≤ ‖f i*(F-H)‖ + ‖(f i-h i)*H‖ := norm_add_le _ _
      _ ≤ A i * (T * (N*δ)) + A i * (m i * δ) * T := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul (k i) ih (norm_nonneg _) (p i))
          (mul_le_mul (d i) b (norm_nonneg _) ((norm_nonneg _).trans (d i)))
      _ = A i * T * ((m i + N)*δ) := by ring

theorem change_factorial {f h : Fin n → ℂ} {A : Fin n → ℝ} {m : Fin n → ℕ}
    (k : ∀ i, ‖f i‖ ≤ A i) (l : ∀ i, ‖h i‖ ≤ A i)
    (d : ∀ i, ‖f i - h i‖ ≤ A i * (m i * δ)) :
    ‖(n.factorial:ℂ)⁻¹ * ∏ i, f i - (n.factorial:ℂ)⁻¹ * ∏ i, h i‖ ≤
      (n.factorial:ℝ)⁻¹ * (∏ i, A i) * ((∑ i, m i : ℕ) * δ) := by
  rw [←mul_sub,norm_mul,norm_inv,Complex.norm_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_left (change_product _ k l d) (by positivity)

#print axioms change_factorial
end FH.CY
