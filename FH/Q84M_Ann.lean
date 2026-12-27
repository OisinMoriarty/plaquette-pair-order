/-
H18: pass from the localized maximal estimate (H16) to the sum over
dyadic annuli.  Use the actual shifted torus distance, and do not invoke
(H16) at radii exceeding the period.
-/
import FH.Q84M_Sup
import FH.HY_H13c

open FH.HI FH.HR
noncomputable section
namespace FH.Q84M

variable {L : ℕ} [NeZero L]

/-- (H16) on a fixed cell for one choice of primitive. The range coefficient
a and support coefficient c are written separately for the rescaling step. -/
def MaxOn (Q : HR.Path L) (F : Link L → ℕ → ℝ → Q.Ω → ℝ) (k : ℕ)
    (a c B q : ℝ) : Prop :=
  ∀ (w : Link L → ℝ) (ρ : ℝ), 1 ≤ ρ → ρ ≤ a * L →
    ((Finset.univ.filter fun i => w i ≠ 0).card : ℝ) ≤ c * ρ^2 →
    XBound Q F k w (B * Real.log (2 + ρ) ^ q * Real.sqrt (∑ i, w i ^ 2))

/-- The last clause of HR.H_10 on one cell, with exponent q. -/
def H16 (Q : HR.Path L) (k : ℕ) (C B q : ℝ) : Prop :=
  ∀ F, (F = Q.A ∨ F = Q.C) → MaxOn Q F k C C B q

/-- Summation input supplied by HY.h11_dyadic, or by HI.H_11. -/
def Dyadic (K : ℕ) (q S : ℝ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ 1/2 → ∀ M : ℕ,
    ∑ n ∈ Finset.range M, (((2:ℝ)^n)⁻¹ + u) * (1 + u^8 * (2:ℝ)^n)^(-(K:ℤ)) *
      (Real.log (2 + (2:ℝ)^n))^q ≤ S

def slice (y : Link L → HI.Site L) (w : Link L → ℝ) (ρ : ℝ) (i : Link L) : ℝ :=
  if ρ ≤ 1 + dinf (y i) ∧ (1 + dinf (y i) : ℝ) < 2 * ρ then w i else 0

theorem radius_le (z : HI.Site L) : 1 + dinf z ≤ L := by
  have h : ∀ x : ZMod L, 2 * (rep L x).natAbs ≤ L := fun x => by
    have : (2:ℝ) * ((rep L x).natAbs : ℝ) ≤ L := by
      rw [Int.cast_natAbs, Int.cast_abs]
      exact rep_bd x
    exact_mod_cast this
  have hL := NeZero.pos L
  have hx := h z.1
  have hy := h z.2
  unfold dinf
  omega

theorem slice_support {ρ : ℝ} (hρ : 1 ≤ ρ) (y : Link L → HI.Site L)
    (hy : ∀ j, Function.Injective fun z => y (z, j)) (w : Link L → ℝ) :
    ((Finset.univ.filter fun i => slice y w ρ i ≠ 0).card : ℝ) ≤ 50 * ρ^2 := by
  classical
  have h := HY.ann hρ y hy (fun _ => 1) zero_le_one (fun _ _ _ => le_rfl)
  rw [mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (if_neg hn)

theorem sum_slice (y : Link L → HI.Site L) (w : Link L → ℝ) :
    (fun i => ∑ n ∈ Finset.range (Nat.log 2 L + 1), slice y w (2^n) i) = w := by
  funext i
  let r := 1 + dinf (y i)
  have h0 : r ≠ 0 := by unfold r; omega
  have hm : Nat.log 2 r ∈ Finset.range (Nat.log 2 L + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (radius_le (y i))))
  have he : ∀ n : ℕ, ((2:ℝ)^n ≤ 1 + dinf (y i) ∧
      (1 + dinf (y i) : ℝ) < 2 * 2^n) ↔ Nat.log 2 r = n := by
    intro n
    have eq : (1 + dinf (y i) : ℝ) = r := by unfold r; push_cast; rfl
    rw [eq, ← pow_succ']
    constructor
    · rintro ⟨h, h'⟩
      exact Nat.log_eq_of_pow_le_of_lt_pow (by exact_mod_cast h) (by exact_mod_cast h')
    · rintro rfl
      exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 h0,
        by exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by norm_num) r⟩
  rw [Finset.sum_eq_single_of_mem _ hm]
  · exact if_pos ((he _).mpr rfl)
  · intro n _ hn
    exact if_neg (fun h => hn ((he n).mp h).symm)

theorem slice_norm (y : Link L → HI.Site L) (w : Link L → ℝ)
    (z : Link L → ℂ) (hw : ∀ i, |w i| ≤ ‖z i‖) (ρ : ℝ) :
    ∑ i, slice y w ρ i ^ 2 ≤
      ∑ i, if ρ ≤ 1 + dinf (y i) ∧ (1 + dinf (y i) : ℝ) < 2 * ρ then ‖z i‖^2 else 0 := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold slice
  split_ifs
  · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
  · simp

/-- A single estimate handles both real and imaginary parts, for columns
and rows. Constants are independent of the site, cell, momentum and size. -/
theorem ann_to_X {Q : HR.Path L} {F : Link L → ℕ → ℝ → Q.Ω → ℝ} {k K : ℕ}
    {u q S C B : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (hS : Dyadic K q S)
    (hB : 0 ≤ B) (h16 : MaxOn Q F k 1 50 B q)
    (y : Link L → HI.Site L) (hy : ∀ j, Function.Injective fun z => y (z, j))
    (w : Link L → ℝ) (z : Link L → ℂ) (hw : ∀ i, |w i| ≤ ‖z i‖)
    (h : ∀ ρ : ℝ, 1 ≤ ρ →
      (∑ i, if ρ ≤ 1 + dinf (y i) ∧ (1 + dinf (y i) : ℝ) < 2 * ρ then ‖z i‖^2 else 0)
        ≤ (C * (ρ⁻¹ + u) * (1 + u^8 * ρ)^(-(K:ℤ)))^2) :
    XBound Q F k w (B * |C| * |S|) := by
  let M := Nat.log 2 L + 1
  let a (n : ℕ) := (B * |C|) * ((((2:ℝ)^n)⁻¹ + u) * (1 + u^8 * (2:ℝ)^n)^(-(K:ℤ)) *
      (Real.log (2 + (2:ℝ)^n)) ^ q)
  have hs : ∑ n ∈ Finset.range M, a n ≤ B * |C| * |S| := by
    unfold a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hS u hu hu' M).trans (le_abs_self S)) (by positivity)
  rw [← sum_slice y w]
  refine (XBound.sum (Finset.range M) (fun n => slice y w (2^n)) a ?_).mono hs
  intro n hn
  have hρ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hρ' : (2:ℝ)^n ≤ 1 * L := by
    rw [one_mul]
    have hn' : n ≤ Nat.log 2 L := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hn').trans
      (Nat.pow_log_le_self 2 (NeZero.ne L))
  refine (h16 _ _ hρ hρ' (slice_support hρ y hy w)).mono ?_
  have hZ := Real.sqrt_le_sqrt ((slice_norm y w z hw (2^n)).trans (h _ hρ))
  have hv : 0 ≤ ((2:ℝ)^n)⁻¹ + u := by positivity
  have hp : 0 ≤ (1 + u^8 * (2:ℝ)^n)^(-(K:ℤ)) := by positivity
  rw [Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hv] at hZ
  have hl : 0 ≤ Real.log (2 + (2:ℝ)^n) := Real.log_nonneg (by linarith)
  refine (mul_le_mul_of_nonneg_left hZ (mul_nonneg hB (Real.rpow_nonneg hl q))).trans ?_
  unfold a
  exact le_of_eq (by ring)

end FH.Q84M
#print axioms FH.Q84M.sum_slice
#print axioms FH.Q84M.slice_support
#print axioms FH.Q84M.ann_to_X
