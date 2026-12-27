/-
  Local comparisons with the conjugate cost. The linear term vanishes
  on integrating a zero-trace laminate inside its supporting cube.
-/
import FH.SH_VCharge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {c C M A B τ H R : ℝ}
def budget (q : V → ℝ) (A B H τ : ℝ) (x v y : V) :=
  FHE.conj q x + 3*τ + penalty A B H τ * FHE.sq (x-v) + 4*B*FHE.sq (x-y)

theorem exposed (h : FHE.E1 q c C) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    {b z : V} (hcap : nE b ≤ M/c) (hz : z ∈ Slim q b) :
    ∃ a : Slope q (radius c C M), ∀ x v y p : V, v+p=z →
      price A B (some a) (x+p) ≤ budget q A B (M/c) τ x v y + FHE.dot p b := by
  obtain ⟨a,he,hc⟩ := near_slope h hcap hz (show 0 < min τ (τ/(2*A+1)) by positivity)
  refine ⟨a,fun x v y p hv => ?_⟩
  have hd := young (x := v-x) hcap ht
  rw [dot_sub_left,vrev] at hd
  have he' : (2*A+1)*FHE.sq (z-a.v) ≤ τ :=
    (le_div_iff₀' (by positivity)).mp (he.trans (min_le_right _ _))
  have hc' := hc.trans (add_le_add le_rfl (min_le_left _ _))
  rw [← hv,dot_add_left] at hc'
  have he2 := vadd (x-v) (z-a.v)
  rw [show (x-v)+(z-a.v) = x+p-a.v by rw [← hv];abel] at he2
  rw [price,budget,penalty]
  linarith only [he',hc',hd,le_conj h x b,mul_le_mul_of_nonneg_left he2 ha,sq_nn (z-a.v),
    mul_nonneg hb (sq_nn (x-v)),mul_nonneg hb (sq_nn (x-y))]

theorem exceptional (h : FHE.E1 q c C) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    {b v p : V} (hcap : nE b ≤ H) (hv : nE v ≤ M) (hp : ∀ i, |p i| ≤ R) (x y : V) :
    B * FHE.sq (x+p) ≤ budget q A B H τ x v y + (FHE.dot p b + loss B M H R) := by
  have h1 := vadd (x-v) (v+p)
  rw [show (x-v)+(v+p) = x+p by abel] at h1
  have h2 := vadd v p
  have h3 := (abs_le.1 (sq_le_two p b)).1
  have h4 := vcoord hp
  have h5 := vbnd hv
  have h6 := vbnd hcap
  rw [budget,loss]
  linarith only [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 hb,h3,h4,h6,
    mul_le_mul_of_nonneg_left h4 hb, mul_le_mul_of_nonneg_left h5 hb,conj_nn h x,ht,
    mul_le_mul_of_nonneg_right (penalty_ge (H:=H) (B:=B) ha ht) (sq_nn (x-v)),
    mul_nonneg hb (sq_nn (x-y))]

theorem reject_high (h : FHE.E1 q c C) (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    {v y : V} (hhi : 4*nE y ≤ nE v) (x : V) :
    B * FHE.sq x ≤ budget q A B H τ x v y := by
  rw [budget]
  linarith only [mul_le_mul_of_nonneg_left (high (x:=x) hhi) hb,conj_nn h x,ht,
    mul_le_mul_of_nonneg_right (penalty_ge (H:=H) (B:=B) ha ht) (sq_nn (x-v)),
    mul_nonneg hb (sq_nn (x-v))]

#print axioms exposed
#print axioms exceptional
#print axioms reject_high
end FH.QG.SH.VF
