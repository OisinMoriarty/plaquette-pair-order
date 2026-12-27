/-
FH.R8_PRate. Existence of the open pressure for any admissible fixed
potential. A seam correction of order 1/m makes the infimum of the
finite-cube pressures the exact limit.
-/
import FH.R8_PBase
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR

variable {S : State} {str cμ : ℝ} {Φ : MPot}

/-- Coefficient of the finite-side seam correction. -/
def seam (S : State) : ℝ := 6 * (16 + 2112 * S.P.τ) / b₀

lemma seam_pos (S : State) : 0 < seam S := by
  have := S.P.hτ
  unfold seam b₀
  positivity

def adjusted (S : State) (str : ℝ) (m : ℕ) : ℝ := rate S str m + seam S / m

/-- Open pressure as an infimum over finite volumes. -/
def pressure (S : State) (str : ℝ) : ℝ := sInf (Set.range fun m : ℕ => adjusted S str (m + 1))

theorem Fixed.upper (h : Fixed S str cμ Φ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ n : ℕ, m ≤ n → rate S str n ≤ adjusted S str m + C / n := by
  let K := KQ.Kb S.P.τ cμ + |rate S str m|
  refine ⟨3 * |K| * m, fun n hn => ?_⟩
  let k := n / m
  let r := n % m
  have kn : n = k * m + r := by
    unfold k r
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod n m).symm
  have hk : 1 ≤ k := (Nat.one_le_div_iff hm).2 hn
  have hr : r ≤ m := (Nat.mod_lt n hm).le
  have m0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have n0 : 0 < (n : ℝ) := m0.trans_le (by exact_mod_cast hn)
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have n1 : (k : ℝ) * m ≤ n := by exact_mod_cast (show k * m ≤ n by omega)
  have a : (16 + 2112 * S.P.τ) * (3 * ((k : ℝ) + 1)) ≤
      seam S / m * ((b₀ : ℝ) * n) := by
    unfold seam
    rw [div_mul_eq_mul_div, le_div_iff₀ m0, div_mul_eq_mul_div, le_div_iff₀ b0]
    have g : 3 * ((k : ℝ) + 1) * m ≤ 6 * (n : ℝ) := by nlinarith
    have := S.P.hτ
    linarith only [mul_le_mul_of_nonneg_left g
      (show 0 ≤ (16 + 2112 * S.P.τ) * b₀ by positivity)]
  have b : K * (3 * ((b₀ : ℝ) * r)) ≤ (3 * |K| * m / n) * ((b₀ : ℝ) * n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ n0]
    have r1 := mul_le_mul (le_abs_self K) (show (r : ℝ) ≤ m by exact_mod_cast hr)
      (Nat.cast_nonneg _) (abs_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right r1
      (show 0 ≤ 3 * (b₀ : ℝ) * n by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < ((b₀ : ℝ) * n) ^ 3 by positivity)
  refine (h.divide kn hk hm).trans ?_
  unfold adjusted
  unfold K at b
  linarith only [mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg ((b₀ : ℝ) * n))]

theorem Fixed.press_le (h : Fixed S str cμ Φ) {m : ℕ} (hm : 1 ≤ m) :
    pressure S str ≤ adjusted S str m := by
  have hl : BddBelow (Set.range fun m : ℕ => adjusted S str (m + 1)) := by
    refine ⟨-3 * S.P.ε₀, ?_⟩
    rintro _ ⟨n,rfl⟩
    have := seam_pos S
    exact (h.rate_low _).trans (le_add_of_nonneg_right (by positivity))
  exact csInf_le hl ⟨m-1, by simp only [Nat.sub_add_cancel hm]⟩

lemma small_div (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < ε := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (C / ε),
    eventually_gt_atTop (0 : ℕ)] with n hn h0
  rw [div_lt_iff₀ (show 0 < (n : ℝ) by positivity)]
  rw [mul_comm]
  exact (div_lt_iff₀ he).1 hn

theorem Fixed.rate_limit (h : Fixed S str cμ Φ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, pressure S str - ε ≤ rate S str n ∧ rate S str n ≤ pressure S str + ε := by
  let A := Set.range fun m : ℕ => adjusted S str (m + 1)
  have ha : A.Nonempty := Set.range_nonempty _
  have lt : sInf A < pressure S str + ε / 2 := by change pressure S str < _; linarith
  obtain ⟨_, ⟨m, rfl⟩, hl⟩ := exists_lt_of_csInf_lt ha lt
  obtain ⟨C, hC⟩ := h.upper (Nat.succ_pos m)
  filter_upwards [eventually_ge_atTop (m+1), small_div C (half_pos he), small_div (seam S) he]
    with n hn cn an
  have lo := h.press_le ((Nat.succ_pos m).trans_le hn)
  unfold adjusted at lo
  exact ⟨by linarith only [lo, an], by linarith only [hC n hn, cn, hl]⟩

/-- The open limit exists. This proof does not use the comparison with the
    infinite-volume pressure of the original model. -/
theorem Fixed.pres (h : Fixed S str cμ Φ) :
    PresOk str {S with P := {S.P with p := pressure S str}} := by
  intro ε he
  filter_upwards [h.rate_limit he] with n hn
  change ((_ : ℝ) : EReal) ≤ openSup S str (cubeBox n) 0 ∧ openSup S str (cubeBox n) 0 ≤ ((_ : ℝ) : EReal)
  rw [← h.rate_eq, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨mul_le_mul_of_nonneg_right hn.1 (cube_pos n).le, mul_le_mul_of_nonneg_right hn.2 (cube_pos n).le⟩

end FH.R8
#print axioms FH.R8.Fixed.pres
