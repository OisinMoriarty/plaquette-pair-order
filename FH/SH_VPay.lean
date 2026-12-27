/-
  A common cell cap includes the full residual wall cost and the exposed margin.
-/
import FH.SH_VSelect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {Λ ε ε₁ A : ℝ} {n N : ℕ} {U : V → V}
variable {D : V → ℝ} {v : Fin N → V} {φ : Table} {l : FluxSys_D}

def ceiling (D : V → ℝ) (A Λ ε₁ : ℝ) (n : ℕ) (φ : Table) (U : V → V) (l : FluxSys_D) :=
  encode fun k : Cx n => bill D k + A * localEn (RT n φ) U k + wt n * ε₁ + Λ * debt n l (key k)

theorem total (hi : IntegrableOn D Q) (hu : L2v Q U) (A Λ ε₁ : ℝ) (n : ℕ) (φ : Table)
    (l : FluxSys_D) :
    ∑ k ∈ cubes n, ceiling D A Λ ε₁ n φ U l k =
      (∫ x in Q, D x) + A * en Q (fun x => RT n φ x - U x) + ε₁ +
        Λ * ∑ k : Cx n, debt n l (key k) := by
  rw [key_sum,int_Q hi n,en,int_Q ((RT_bdd n φ).L2.sub hu).isq n]
  have e : ∑ _ : Cx n, wt n * ε₁ = ε₁ := by rw [← Finset.sum_mul,wt_ones,one_mul]
  simp only [ceiling,encode_key,Finset.sum_add_distrib,e,bill,localEn,en]
  rw [Finset.mul_sum,Finset.mul_sum]

theorem good_rate (hΛ : 0 ≤ Λ) (k : Cx n) (i : Fin N) (hk : inside k)
    (hε : 0 < ε) (h : 4 * err (RT n φ) k (v i) ≤ wt n * (ε / 4)^2)
    (he : wt n * FHE.conj q (v i) ≤ bill D k + A * localEn (RT n φ) U k) :
    Rated q Λ ε ε₁ n (side φ) (anchor n l φ) (ceiling D A Λ ε₁ n φ U l) v (key k) := by
  refine Or.inl ⟨i,⟨hk 0,hk 1,hk 2,close_sides _ _ _ (by positivity) h⟩,?_⟩
  rw [FHE.qstar_eq,ceiling,encode_key]
  have e : (FHE.conj q (v i) + ε₁) / 8 ^ n = wt n * FHE.conj q (v i) + wt n * ε₁ := by
    unfold wt; ring
  rw [e]
  exact (add_le_add he le_rfl).trans (le_add_of_nonneg_right (mul_nonneg hΛ (debt_nn ..)))

theorem bad_rate (hε : 0 ≤ ε₁) (k : Cx n)
    (he : Λ * (4 * err (RT n φ) k 0) ≤ bill D k + A * localEn (RT n φ) U k) :
    Rated q Λ ε ε₁ n (side φ) (anchor n l φ) (ceiling D A Λ ε₁ n φ U l) v (key k) := by
  right
  rw [anchor_pay,ceiling,encode_key,mul_add]
  exact add_le_add (he.trans (le_add_of_nonneg_right (mul_nonneg (wt_pos n).le hε))) le_rfl

#print axioms total
#print axioms good_rate
#print axioms bad_rate
end FH.QG.SH.VF
