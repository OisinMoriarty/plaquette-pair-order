/-
FH.E9_Sign. Nonnegative trace density for a strictly monotone regularization, with divergence-free derivative columns.
-/
import FH.E9_Mixed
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

theorem Jac.field (p : Jac U P Y) : L2v U P := by_comp fun i => (p i).fn

theorem Jac.mono (p : Jac U P Y) (m : MeasurableSet U) (e : W ⊆ U) : Jac W P Y :=
  fun i => (p i).mono m e

theorem ae_self (h : W12 (Qs R x) u P) (p : Jac (Qs R x) P Y) (hs : s < R) :
    ∀ᵐ y ∂volume.restrict (Qs s x), SelfAdj (Y y) := by
  have e : ∀ᵐ y ∂volume.restrict (Qs s x), ∀ i j, Y y i j = Y y j i :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hess_entry h p hs i j
  exact e.mono fun _ q => self_of_sym q

theorem ae_mu (h : W12 (Qs R x) u P) (ha : Law C F A t L)
    (p : Jac (Qs R x) P Y) (z : Jac (Qs R x) (fun y => A (P y)) Z') (hs : s < R) :
    ∀ᵐ y ∂volume.restrict (Qs s x), 0 ≤ mu (Z' y) := by
  filter_upwards [ae_self h p hs,ae_tangent ha p z hs] with y d k
  obtain ⟨g,b⟩ := k
  exact mu_nn d b.compatible

def column (Y : V → Tensor) (j : Fin 3) (x : V) : V := fun i => Y x i j

theorem Jac.col (p : Jac U P Y) (j : Fin 3) : L2v U (column Y j) :=
  by_comp fun i => (p i).gr.comp j

theorem Jac.free_col (p : Jac U P Y) (d : DivFree U P) (j : Fin 3) :
    DivFree U (column Y j) := by
  intro η hη
  have z := d _ (hη.der j)
  rw [ip_split (hη.der j).gr₂ p.field] at z
  rw [ip_split hη.gr₂ (p.col j)]
  have e (i : Fin 3) :
      (∫ y in U, column Y j y i * grad η y i) =
      -(∫ y in U, P y i * grad (fun z => grad η z j) y i) := by
    have k := (p i).weak _ (hη.der i) j
    change (∫ y in U, P y i * second η y i j) = -∫ y in U, column Y j y i * grad η y i at k
    change _ = -(∫ y in U, P y i * second η y j i)
    simp only [second_symm hη.1 _ i j] at k
    rw [k,neg_neg]
  rw [Finset.sum_congr rfl (fun i _ => e i),Finset.sum_neg_distrib,z,neg_zero]

theorem Jac.int_mu (p : Jac U P Y) : IntegrableOn (fun x => mu (Y x)) U :=
  integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => ((p i).gr.comp j).pair ((p j).gr.comp i)

#print axioms ae_mu
#print axioms Jac.free_col
end FHE.Interior
