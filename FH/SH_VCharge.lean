/-
  An exposed cell pays its conjugate value and an adjustable squared
  mismatch. All other cells pay a fixed multiple of the energy.
-/
import FH.SH_VSlope
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {c C M A B τ H : ℝ}
def price {q : V → ℝ} {M : ℝ} (A B : ℝ) : Option (Slope q M) → V → ℝ
  | some a, x => FHE.conj q a.v + A * FHE.sq (x-a.v)
  | none, x => B * FHE.sq x

def penalty (A B H τ : ℝ) := 2*A + 2*B + H^2 / τ
def loss (B M H R : ℝ) := 4*B*(M^2 + 3*R^2) + (3*R^2 + H^2)/2

theorem penalty_ge (ha : 0 ≤ A) (ht : 0 < τ) : 2*B ≤ penalty A B H τ := by
  unfold penalty
  linarith [show 0 ≤ H^2 / τ by positivity]
theorem loss_nn (hb : 0 ≤ B) (M H R : ℝ) : 0 ≤ loss B M H R := by unfold loss; positivity

theorem vadd (x y : V) : FHE.sq (x+y) ≤ 2*FHE.sq x + 2*FHE.sq y := by
  have h := (abs_le.1 (sq_le_two x y)).2
  rw [sq_add]
  linarith
theorem vrev (x y : V) : FHE.sq (x-y) = FHE.sq (y-x) := by rw [← neg_sub,sq_neg']
theorem vbnd {x : V} (h : nE x ≤ M) : FHE.sq x ≤ M^2 := by
  rw [← nE_sq]
  exact pow_le_pow_left₀ (nE_nn _) h 2
theorem vcoord {x : V} (h : ∀ i, |x i| ≤ M) : FHE.sq x ≤ 3*M^2 := by
  calc
    _ ≤ ∑ _i : Fin 3, M^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp

theorem young {x b : V} (hb : nE b ≤ H) (ht : 0 < τ) :
    FHE.dot x b ≤ τ + H^2/τ * FHE.sq x := by
  have he := (dot_le x b).trans (mul_le_mul_of_nonneg_left hb (nE_nn _))
  have hn := sq_nonneg (τ - H*nE x)
  rw [← nE_sq]
  refine he.trans ?_
  field_simp
  nlinarith [sq_nonneg (τ+H*nE x)]

theorem high {x v y : V} (hxy : 4*nE y ≤ nE v) :
    FHE.sq x ≤ 4*FHE.sq (x-y) + FHE.sq (x-v) := by
  rcases le_total (nE x) (2*nE y) with h|h
  · have ht := nE_add (v-x) x
    rw [sub_add_cancel] at ht
    have h1 := vbnd (x := x) (M := nE (v-x)) (by linarith)
    rw [nE_sq,vrev] at h1
    linarith [sq_nn (x-y)]
  · have ht := nE_add (x-y) y
    rw [sub_add_cancel] at ht
    have h1 := vbnd (x := x) (M := 2*nE (x-y)) (by linarith)
    rw [mul_pow,nE_sq] at h1
    linarith [sq_nn (x-v)]

#print axioms young
#print axioms high
end FH.QG.SH.VF
