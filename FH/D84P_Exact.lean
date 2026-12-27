/-
Exact-side input to H.10(a–c), specialized to finite thermal traces.
The normalization q may include the ratio of the exact zero-probe trace to
the positive-law normalization from H.7.
-/
import FH.D84P_Rectangle
import FH.D84P_Probe

open Matrix FH.HI
noncomputable section
namespace FH.HR.D84P

variable {n : Type} [Fintype n] [DecidableEq n]
variable {L : ℕ} [NeZero L]

/-- The rate observable O and the two Hermitian currents J are inserted
in a heat trace.  The coordinate time in the cell has physical scale a. -/
def heatResponses (β a q : ℝ) (Y : Matrix n n ℂ)
    (O : Link L → Matrix n n ℂ) (J : Bool → (Link L → ℝ) → Matrix n n ℂ) :
    Responses L where
  one i := q * a * (HI.gib β Y (O i)).re
  count w s t := q * a^2 * rectangle β a Y (weighted O w) s t
  signed b w s t := q * a^2 * rectangle β a Y (J b w) s t

variable [Nonempty n] {Y : Matrix n n ℂ} {O : Link L → Matrix n n ℂ}
variable {J : Bool → (Link L → ℝ) → Matrix n n ℂ}
variable {β a q A M η δ₀ : ℝ}

/-- No bound on the signed currents is needed.  Their Hermiticity alone
supplies the correct sign for arbitrary directions. -/
theorem exact_heat (hY : Herm Y) (hO : ∀ i, Herm (O i)) (hA : ∀ i, opN (O i) ≤ A)
    (hJ : ∀ b w, Herm (J b w)) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β)
    (hq : 0 ≤ q) (hm₁ : q * a * A ≤ M) (hm₂ : q * a^2 * A^2 ≤ M) :
    ExactBounds (heatResponses β a q Y O J) M := by
  constructor
  · intro i
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((gib_abs hY β (O i)).trans (hA i))) (mul_nonneg hq ha)).trans hm₁
  · intro w s t _ hst _ hw
    have h := weighted_rectangle hY O w hO hA hβ ha hab hst (by linarith)
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg hq (sq_nonneg a))).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₂ (sq_nonneg _))
      (sq_nonneg _)
  · intro b w s t _ hst _
    exact mul_nonneg (mul_nonneg hq (sq_nonneg a)) (rectangle_nonneg hY (hJ b w) β a hst)

/-- A budget depending only on the H.7 ratio constant H, the maximum cell
scale B and the rate operator bound A. -/
def heatBudget (H B A : ℝ) : ℝ :=
  max 1 (max ((1+H) * B * A) ((1+H) * B^2 * A^2))

theorem heatBudget_one (H B A : ℝ) : 1 ≤ heatBudget H B A := le_max_left _ _

/-- The H.7 ratio error can be handled before choosing R₀, ε or L. -/
theorem exact_ratio {H B : ℝ} (hY : Herm Y) (hO : ∀ i, Herm (O i))
    (hA : ∀ i, opN (O i) ≤ A) (hJ : ∀ b w, Herm (J b w))
    (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β) (hB : a ≤ B)
    (hq : 0 ≤ q) (hH : 0 ≤ H) (hη : η ≤ 1) (herr : |q-1| ≤ H * η)
    (hM : heatBudget H B A ≤ M) :
    ExactBounds (heatResponses β a q Y O J) M := by
  have hq' : q ≤ 1+H := by
    linarith only [(abs_le.mp herr).2, mul_le_mul_of_nonneg_left hη hH]
  have hA' : 0 ≤ A := (opN_nonneg _).trans (hA (0,false))
  have hH' : 0 ≤ 1+H := by linarith
  have hb := (le_max_right _ _).trans hM
  apply exact_heat hY hO hA hJ hβ ha hab hq
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul hq' hB ha hH') hA').trans
      ((le_max_left _ _).trans hb)
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hq' (pow_le_pow_left₀ ha hB 2) (sq_nonneg _) hH') (sq_nonneg _)).trans
      ((le_max_right _ _).trans hb)

/-- Apply the finite matrix estimates to a cell of the positive law.
The remaining input is the physical identification of the corrected jets
and the kernel variation bounds in Identities. -/
theorem probes_of_ratio {Q : Path L} {k : ℕ} {H B : ℝ}
    (hY : Herm Y) (hO : ∀ i, Herm (O i)) (hA : ∀ i, opN (O i) ≤ A)
    (hJ : ∀ b w, Herm (J b w)) (hβ : 0 < β) (ha : 0 ≤ a) (hab : a ≤ β)
    (hB : a ≤ B) (hq : 0 ≤ q) (hH : 0 ≤ H) (hη : η ≤ 1) (herr : |q-1| ≤ H * η)
    (hM : heatBudget H B A ≤ M)
    (hi : Identities Q k M η δ₀ (heatResponses β a q Y O J)) : Probes Q k M η δ₀ :=
  ⟨_, hi, exact_ratio hY hO hA hJ hβ ha hab hB hq hH hη herr hM⟩

#print axioms exact_heat
#print axioms heatBudget_one
#print axioms exact_ratio
#print axioms probes_of_ratio

end FH.HR.D84P
