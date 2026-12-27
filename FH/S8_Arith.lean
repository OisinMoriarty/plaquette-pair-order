/-
FH.S8_Arith. The surface budget at arbitrary finite activity.
-/
import FH.S8_Clock
import FH.R7_D4c
import FH.F_Cite2
open scoped ENNReal
noncomputable section
namespace FH.S8
open FH FH.R7
variable {P : Params} {Ha : ℝ≥0∞} {s b M : ℝ}

def slabC (τ b M : ℝ) := 150 + (2*τ*M+3)*4*b

theorem br_le (P : Params) (Ha : ℝ≥0∞) (hs : 1 ≤ s) :
    s^2 ≤ br12 P Ha s := by
  unfold br12; have := Real.log_nonneg hs
  have h : 0 ≤ s := by linarith
  exact le_add_of_nonneg_left (by positivity)

theorem arith (hl : Lg P.τ P.σ s) (hb : 0 ≤ b) (hm : |P.μ| ≤ M)
    {n F G V : ℝ} (hn : n ≤ s^(2+3*P.σ)) (hF : F ≤ 20*s^2)
    (hG : G ≤ s^(2+P.σ)+n*(s^P.σ+s^(4*P.σ))) (hV : V ≤ 4*b*s^2) :
    (5*n+F)*Ha.toReal + (2*(F*(s^P.σ+s^(4*P.σ))) + 5*G) +
      (P.τ * |P.μ| * (2*V) + 3*V) ≤ slabC P.τ b M * br12 P Ha s := by
  have ht := P.hτ
  have m0 := (abs_nonneg _).trans hm
  have s1 : 1 ≤ s := by linarith [hl.s3]
  have s0 : 0 < s := by linarith
  set a := s^P.σ
  have a1 : 1 ≤ a := by linarith [hl.a]
  have a0 : 0 ≤ a := by linarith
  have σ : 0 ≤ P.σ := by
    by_contra! neg
    linarith [Real.rpow_le_one_of_one_le_of_nonpos s1 neg.le,hl.a]
  set N := s^(2+3*P.σ)
  set R := s^(4*P.σ)
  have nr : s^2 ≤ N := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le s1 (by linarith)
  have nr0 : 0 ≤ N := by positivity
  have nr1 : a ≤ R := Real.rpow_le_rpow_of_exponent_le s1 (by linarith)
  have nr2 : 0 ≤ R := a0.trans nr1
  have u : (5*n+F)*Ha.toReal ≤ 25*N*Ha.toReal :=
    mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  have v : F*(a+R) ≤ 20*N*(2*R) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have w : n*(a+R) ≤ N*(2*R) := mul_le_mul hn (by linarith) (by positivity) nr0
  have k : P.τ * |P.μ| * (2*V) + 3*V ≤ (2*P.τ*M+3)*4*b*br12 P Ha s := by
    calc
      _ = (2*P.τ*|P.μ| + 3)*V := by ring
      _ ≤ (2*P.τ*|P.μ| + 3)*(4*b*s^2) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ (2*P.τ*M+3)*(4*b*br12 P Ha s) := by
        have t := br_le P Ha s1
        gcongr
      _ = _ := by ring
  unfold slabC
  rw [add_mul (150:ℝ)]
  refine add_le_add ?_ k
  change _ ≤ 150 * (N * (Ha.toReal + R + Real.log s) + s^(2+P.σ) + s^2)
  linarith only [hG,u,v,w,mul_nonneg nr0 (Real.log_nonneg s1), mul_nonneg nr0 nr2,
    mul_nonneg nr0 (ENNReal.toReal_nonneg (a:=Ha)),sq_nonneg s,Real.rpow_nonneg s0.le (2+P.σ)]

#print axioms arith
end FH.S8
