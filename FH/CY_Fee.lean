/-
An explicit power of a common envelope pays for each step of the comparison.
-/
import FH.CY_Bounds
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

def fee (B δ : ℝ) (k : ℕ) := δ * B ^ k

variable (c : Frame D g δ B R ε y)
include c

theorem Frame.d0 : 0 ≤ δ := c.g0.trans c.pay
theorem Frame.B1 : 1 ≤ B := le_trans (by norm_num) c.large
theorem Frame.B0 : 0 ≤ B := zero_le_one.trans c.B1
theorem Frame.ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_right
  (zero_le_one.trans c.scale) (zero_lt_one.trans_le c.B1)

theorem Frame.nonneg (n : ℕ) : 0 ≤ fee B δ n :=
  mul_nonneg c.d0 (pow_nonneg c.B0 _)

theorem Frame.mono (e : n ≤ m) : fee B δ n ≤ fee B δ m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.B1 e) c.d0

theorem Frame.grow (n : ℕ) : δ ≤ fee B δ n :=
  le_mul_of_one_le_right c.d0 (one_le_pow₀ c.B1)

theorem Frame.split (n : ℕ) : fee B δ n + fee B δ n ≤ fee B δ (n+1) := by
  have k := mul_le_mul_of_nonneg_left (show 2 ≤ B from le_trans (by norm_num) c.large)
    (c.nonneg n)
  unfold fee at k ⊢
  rw [pow_succ]
  linarith

theorem Frame.raise {k : ℕ} (a : n ≤ k) (b : m ≤ k) :
    fee B δ n + fee B δ m ≤ fee B δ (k+1) :=
  (add_le_add (c.mono a) (c.mono b)).trans (c.split k)

omit c in
theorem fee_succ (B δ : ℝ) (n : ℕ) : fee B δ (n+1) = fee B δ n * B := by
  unfold fee;rw [pow_succ,mul_assoc]

omit c in
theorem fee_zero (B δ : ℝ) : fee B δ 0 = δ := by simp [fee]

theorem Frame.exp_bound {v : ℂ} (p : ‖v‖ ≤ Real.log B) : ‖Complex.exp v‖ ≤ B := by
  rw [Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((Complex.re_le_norm v).trans p)).trans_eq
    (Real.exp_log (zero_lt_one.trans_le c.B1))

theorem Frame.exp_compare {u v : ℂ} {r : ℝ} (p : ‖u‖ ≤ Real.log B) (q : ‖v‖ ≤ Real.log B)
    (h : ‖u-v‖ ≤ r) : ‖Complex.exp u - Complex.exp v‖ ≤ r * B := by
  rw [mul_comm r]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h c.B0)
  have hp : u ∈ Metric.closedBall 0 (Real.log B) := mem_closedBall_zero_iff.mpr p
  have hq : v ∈ Metric.closedBall 0 (Real.log B) := mem_closedBall_zero_iff.mpr q
  exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f:=Complex.exp)
    (fun _ _ => Complex.differentiableAt_exp)
    (fun x hx => by rw [Complex.deriv_exp];exact c.exp_bound (mem_closedBall_zero_iff.mp hx))
    (convex_closedBall _ _) hq hp

#print axioms Frame.exp_compare
end FH.CY
