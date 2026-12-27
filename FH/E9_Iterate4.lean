/-
FH.E9_Iterate4. Geometric absorption of fourth moments and a scalar Young inequality.
-/
import FH.E9_Scale8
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

theorem iteration₄ {g : ℝ → ℝ} (hc : 0 ≤ C) (hr : 0 < ρ) (hs : ρ < s)
    (w : ∀ r, 0 < r → r < s → g r ≤ M)
    (b : ∀ r a, 0 < r → r < a → a < s → g r ≤ g a/32 + C/(a-r)^4) :
    g ρ ≤ 32*C/(s-ρ)^4 := by
  have e : ∀ n : ℕ, ∀ r, 0 < r → r < s → g r ≤ 32*C/(s-r)^4+(1/32)^n*M := by
    intro n
    induction n with
    | zero =>
      intro r h a
      rw [pow_zero,one_mul]
      exact (w r h a).trans (le_add_of_nonneg_left
        (div_nonneg (mul_nonneg (by norm_num) hc) (fourth_nn _)))
    | succ n ih =>
      intro r h a
      let m := (r+s)/2
      have v : r < m := by unfold m;linarith
      have u : m < s := by unfold m;linarith
      refine (b r m h v u).trans ((add_le_add
        (div_le_div_of_nonneg_right (ih m (h.trans v) u) (by norm_num : (0:ℝ) ≤ 32)) le_rfl).trans_eq ?_)
      rw [show s-m = (s-r)/2 by unfold m;ring,show m-r = (s-r)/2 by unfold m;ring,pow_succ _ n]
      simp only [div_pow,div_div_eq_mul_div]
      ring
  have t := (tendsto_const_nhds (x:=32*C/(s-ρ)^4)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/32)
      (by norm_num)).mul_const M)
  rw [zero_mul,add_zero] at t
  exact ge_of_tendsto t (Eventually.of_forall fun n => e n ρ hr hs)

theorem young₄ {s e d x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    C * Real.sqrt (18874368*s*x) / d^2 * e ≤
      x/32 + 150994944*C^2*s*e^2 / d^4 := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ 18874368*s)]
  let z := C*Real.sqrt (18874368*s)*e / d^2
  have h : z^2 = C^2*(18874368*s)*e^2 / d^4 := by
    unfold z
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have j : C * (Real.sqrt (18874368*s)*Real.sqrt x) / d^2 * e = z * Real.sqrt x := by
    unfold z;ring
  have l := sq_nonneg (Real.sqrt x - 16*z)
  rw [j]
  have k : 150994944*C^2*s*e^2 / d^4 = 8*z^2 := by rw [h];ring
  rw [k]
  nlinarith only [l,Real.sq_sqrt hx]

#print axioms iteration₄
#print axioms young₄
end FHE.Interior
