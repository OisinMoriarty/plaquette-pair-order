/-
A dominating kernel bound for both numerator and denominator integrals.
-/
import FH.CY_Pass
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

variable (u : Pass D g δ B R c₀ ε W j y U V F F')
include u

omit u in
theorem exp_prod (c : Frame D g δ B R ε y) {v v' f h : ℂ} {K : ℝ} (k : 0 ≤ K)
    (fv : ‖v'‖ ≤ B) (vv : ‖v-v'‖ ≤ fee B δ 1) (fk : ‖f‖ ≤ K)
    (diff : ‖f-h‖ ≤ K * fee B δ 1) : ‖v*f - v'*h‖ ≤ K * fee B δ 3 := by
  calc
    _ = ‖(v-v')*f + v'*(f-h)‖ := by ring_nf
    _ ≤ ‖(v-v')*f‖ + ‖v'*(f-h)‖ := norm_add_le _ _
    _ ≤ fee B δ 1 * K + B * (K * fee B δ 1) := by
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul vv fk (norm_nonneg _) (c.nonneg 1))
        (mul_le_mul fv diff (norm_nonneg _) c.B0)
    _ = K * (fee B δ 1 + fee B δ 2) := by rw [fee_succ _ _ 1]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.raise (by decide : 1 ≤ 2) le_rfl) k

theorem Pass.integral {F₁ F₂ v w : M.Hist → ℂ} {K : ℝ} (k : 0 ≤ K)
    (t : TC M a R Q) (p : D.good (M.B a (4*R)) ω G) (off : ¬M.has (M.B a (4*R)) G)
    (deep : Deep a R A) (bal : D.balanced A)
    (mf : Measurable F₁) (mh : Measurable F₂)
    (ef : ∀ z, F₁ z = M.wi Q y z * (Complex.exp (U.on (M.cells Q) y z A) * v z))
    (eh : ∀ z, F₂ z = M.wi Q y z * (Complex.exp (V.on (M.cells Q) y z A) * w z))
    (fv : ∀ z, ‖v z‖ ≤ K)
    (diff : ∀ z, D.good (M.B a (4*R)) z A → ‖v z - w z‖ ≤ K * fee B δ 1) :
    ‖(∫ z, F₁ z ∂M.ker g Q A (M.ext Q ω G)) -
      ∫ z, F₂ z ∂M.ker 0 Q A (M.ext Q ω G)‖ ≤ K * fee B δ 5 := by
  have c := u.frame
  obtain ⟨ii,ie⟩ := c.env t _ A bal deep (u.empty t p off).1
  have coup := c.stable.couple t p off deep
  refine (coup.bound c.g0 c.g1 (mul_nonneg k c.B0) (mul_nonneg k (c.nonneg 3))
    mf mh ii (ae_of_all _ fun z => ⟨norm_nonneg _,?_,?_⟩)).trans ?_
  · rw [ef,norm_mul,norm_mul,mul_comm K,mul_comm _ ‖M.wi Q y z‖]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (c.exp_bound (u.side.on t _ _)) (fv z) (norm_nonneg _) c.B0) (norm_nonneg _)
  · intro r
    rw [ef,eh,←mul_sub,norm_mul,mul_comm _ ‖M.wi Q y z‖]
    exact mul_le_mul_of_nonneg_left
      (exp_prod c k (c.exp_bound (u.ref.on t _ _)) (u.old t r) (fv z) (diff z r))
      (norm_nonneg _)
  calc
    _ ≤ (δ*(K*B)+K*fee B δ 3)*B :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right c.pay (mul_nonneg k c.B0)) le_rfl)
        ie (integral_nonneg fun _ => norm_nonneg _)
        (add_nonneg (mul_nonneg c.d0 (mul_nonneg k c.B0)) (mul_nonneg k (c.nonneg 3)))
    _ = K * ((fee B δ 1 + fee B δ 3)*B) := by rw [fee_succ _ _ 0,fee_zero];ring
    _ ≤ _ := by
      rw [fee_succ _ _ 4]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (c.raise (by decide : 1 ≤ 3) le_rfl) c.B0) k

#print axioms Pass.integral
end FH.CY
