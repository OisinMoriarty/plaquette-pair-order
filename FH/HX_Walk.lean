/-
FH.HX_Walk: the two facts about grid averages of I.5 (no wrapping, large powers) and the reduction of `scal` to finitely many powers.
-/
import FH.HX_I7
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## the numbers `u_k` -/
def uu : ℕ → ℝ
  | 0 => 1
  | k+1 => uu k * ((2*k+1) / (2*k+2))
lemma uu_succ (k : ℕ) : uu (k+1) = uu k * ((2*k+1) / (2*k+2)) := rfl
lemma uu_pos (k : ℕ) : 0 < uu k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [uu_succ]; positivity
lemma uu_le (k : ℕ) : uu (k+1) ≤ uu k := by
  rw [uu_succ]; have := uu_pos k
  exact mul_le_of_le_one_right this.le (by rw [div_le_one (by positivity)]; linarith)
lemma uu_one (k : ℕ) : uu k ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (uu_le k).trans ih
lemma uu_central (k : ℕ) : uu k = (Nat.centralBinom k : ℝ) / 4^k := by
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have h' : ((k:ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) = 2 * (2*k+1) * Nat.centralBinom k := by exact_mod_cast h
    rw [uu_succ, ih, pow_succ, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * 4^k : ℝ) * h'
lemma uu_sq (k : ℕ) : uu k ^ 2 * (3*k+1) ≤ 1 := by
  induction k with
  | zero => simp [uu]
  | succ k ih =>
    rw [uu_succ, mul_pow]; push_cast
    have h1 : ((2*(k:ℝ)+1) / (2*k+2))^2 * (3*(k+1)+1) ≤ 3*k+1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc _ = uu k^2 * (((2*(k:ℝ)+1) / (2*k+2))^2 * (3*(k+1)+1)) := by ring
      _ ≤ uu k^2 * (3*k+1) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ 1 := ih
/-- partial sums of the series of `(1-t)^{-1/2}` -/
def RR (M : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (M+1), uu k * t^k
def RD (M : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (M+1), uu k * (k * t^(k-1))
lemma RR_der (M : ℕ) (t : ℝ) : HasDerivAt (RR M) (RD M t) t := by
  unfold RR RD; exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).const_mul _
lemma RR_ode (M : ℕ) (t : ℝ) : 2 * (1 - t) * RD M t = RR M t - (2*M+1) * uu M * t^M := by
  induction M with
  | zero => simp [RD, RR, uu]
  | succ M ih =>
    have e1 : RD (M+1) t = RD M t + uu (M+1) * ((M+1:ℕ) * t^M) := by unfold RD; rw [Finset.sum_range_succ _ (M+1)]; rfl
    have e2 : RR (M+1) t = RR M t + uu (M+1) * t^(M+1) := by unfold RR; rw [Finset.sum_range_succ _ (M+1)]
    have e3 : uu (M+1) * (2*M+2) = uu M * (2*M+1) := by rw [uu_succ]; field_simp
    rw [e1, e2, mul_add, ih]; push_cast; rw [pow_succ]
    linear_combination t^M * e3
lemma RR_nonneg (M : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ RR M t := Finset.sum_nonneg fun k _ => mul_nonneg (uu_pos k).le (pow_nonneg ht k)
lemma RR_le (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : RR M t ≤ 1 / (1 - t) := by
  have h : ∀ M, (1 - t) * RR M t ≤ 1 - uu M * t^(M+1) := by
    intro M; induction M with
    | zero => simp [RR, uu]
    | succ M ih =>
      have e2 : RR (M+1) t = RR M t + uu (M+1) * t^(M+1) := by unfold RR; rw [Finset.sum_range_succ _ (M+1)]
      rw [e2, mul_add]; have := mul_le_mul_of_nonneg_right (uu_le M) (pow_nonneg ht (M+1)); rw [pow_succ t (M+1)]; nlinarith
  rw [le_div_iff₀ (by linarith)]
  have := h M; have := mul_nonneg (uu_pos M).le (pow_nonneg ht (M+1)); linarith
/-- `1 - η_M ≤ (1-t) R_M(t)²` -/
lemma RR_low (M : ℕ) {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) : 1 - (2*M+1) * t^M / (1 - t) ≤ (1 - t) * RR M t ^ 2 := by
  set C := (2*M+1) * t^M / (1 - t) with hC
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (1 - x) * RR M x ^ 2) (-(RR M x * ((2*M+1) * uu M * x^M))) x := by
    intro x
    have h2 := ((hasDerivAt_id x).const_sub 1).mul ((RR_der M x).pow 2)
    refine h2.congr_deriv ?_
    have := RR_ode M x; simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]; linear_combination (RR M x) * this
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (D := Set.Icc 0 t) (convex_Icc 0 t) (f := fun x => (1 - x) * RR M x ^ 2) (C := -C)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Icc] at hx; rw [(hd x).deriv, neg_le_neg_iff, hC]
      have a1 := RR_le M hx.1.le (hx.2.trans h1)
      have a2 : 1 / (1 - x) ≤ 1 / (1 - t) := one_div_le_one_div_of_le (by linarith) (by linarith [hx.2])
      have a3 : (2*M+1) * uu M * x^M ≤ (2*M+1) * t^M := by
        have b1 : x^M ≤ t^M := pow_le_pow_left₀ hx.1.le hx.2.le M
        have b2 := uu_one M; have b3 := (uu_pos M).le
        have b4 : uu M * x^M ≤ 1 * t^M := mul_le_mul b2 b1 (pow_nonneg hx.1.le M) zero_le_one
        rw [mul_assoc]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
      calc _ ≤ 1 / (1 - t) * ((2*M+1) * t^M) := mul_le_mul (a1.trans a2) a3 (mul_nonneg (mul_nonneg (by positivity) (uu_pos M).le) (pow_nonneg hx.1.le M)) (one_div_nonneg.mpr (by linarith))
        _ = _ := by ring)
    0 (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
  have r0 : RR M 0 = 1 := by unfold RR; rw [Finset.sum_range_succ']; simp [uu]
  simp only [r0, sub_zero, one_pow, mul_one] at key
  have hC0 : 0 ≤ C := by have : 0 < 1 - t := by linarith
                         positivity
  nlinarith

/-! ## averages of powers -/
section Avg
variable {L : ℕ} [NeZero L]
/-- grid average -/
def av (F : Site L → ℝ) : ℝ := (Nn L)⁻¹ * ∑ q, F q
/-- `(cos q·A + cos q·B)/2` -/
def gAB (A B q : Site L) : ℝ := (Real.cos (pdot q A) + Real.cos (pdot q B)) / 2
lemma gam_AB (q : Site L) : gam q = gAB (e1 L false) (e1 L true) q := by unfold gam gAB; rw [cos_pj, cos_pj]
lemma Zy_AB (y q : Site L) : Zy y q = gAB y (perp y) q := rfl
lemma chi_nsmul (q x : Site L) (n : ℕ) : chi q (n • x) = chi q x ^ n := by
  induction n with
  | zero => simp [chi_zero]
  | succ n ih => rw [succ_nsmul, chi_add, ih, pow_succ]
/-- the walk expansion -/
lemma gAB_pow (A B q : Site L) (a : ℕ) : ((gAB A B q : ℝ) : ℂ)^a = ((4:ℂ)^a)⁻¹ * ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1),
    ((a.choose i * a.choose j : ℕ) : ℂ) * chi q (i • (A + B) + (j • A + (a - j) • B) - a • (A + B)) := by
  set x := chi q A; set y := chi q B
  have hx : conj x * x = 1 := chi_unit q A
  have hy : conj y * y = 1 := chi_unit q B
  have c : ∀ z : Site L, ((Real.cos (pdot q z) : ℝ) : ℂ) = (chi q z + conj (chi q z)) / 2 := fun z => by rw [cos_chi, Complex.re_eq_add_conj]
  have g : ((gAB A B q : ℝ) : ℂ) = 4⁻¹ * ((x * y + 1) * (x + y) * (conj x * conj y)) := by
    unfold gAB; rw [Complex.ofReal_div, Complex.ofReal_add, c, c]; push_cast
    linear_combination (-(1/4:ℂ) * ((x + y) * (conj y * y) + conj y)) * hx + (-(1/4:ℂ) * (x + y + conj x)) * hy
  rw [g, mul_pow, inv_pow, mul_pow, mul_pow, add_pow, add_pow, Finset.sum_mul_sum, Finset.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_eq_add_neg, chi_add, chi_add, chi_add, ← chi_conj, chi_nsmul, chi_nsmul, chi_nsmul, chi_nsmul, chi_add, map_pow, map_mul, one_pow]
  push_cast; ring
lemma av_chi (x : Site L) : ((Nn L)⁻¹ : ℂ) * ∑ q : Site L, chi q x = if x = 0 then 1 else 0 := by
  rw [chi_sum_q]; split_ifs
  · exact inv_mul_cancel₀ NnC
  · simp
/-- displacement of a walk -/
def wd (A B : Site L) (a i j : ℕ) : Site L := i • (A + B) + (j • A + (a - j) • B) - a • (A + B)
theorem av_joint (A B A' B' : Site L) (a b : ℕ) : av (fun q => gAB A B q ^ a * gAB A' B' q ^ b) = ((4:ℝ)^a * 4^b)⁻¹ *
    ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ∑ i' ∈ Finset.range (b+1), ∑ j' ∈ Finset.range (b+1),
      ((a.choose i * a.choose j * (b.choose i' * b.choose j') : ℕ) : ℝ) * if wd A B a i j + wd A' B' b i' j' = 0 then 1 else 0 := by
  apply Complex.ofReal_injective
  unfold av; push_cast
  simp only [gAB_pow]
  have : ∀ q : Site L, (((4:ℂ)^a)⁻¹ * ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ((a.choose i * a.choose j : ℕ) : ℂ) * chi q (wd A B a i j)) *
      (((4:ℂ)^b)⁻¹ * ∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (b+1), ((b.choose i * b.choose j : ℕ) : ℂ) * chi q (wd A' B' b i j)) =
      ((4:ℂ)^a * 4^b)⁻¹ * ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (a+1), ∑ i' ∈ Finset.range (b+1), ∑ j' ∈ Finset.range (b+1),
        ((a.choose i * a.choose j * (b.choose i' * b.choose j') : ℕ) : ℂ) * chi q (wd A B a i j + wd A' B' b i' j') := by
    intro q; rw [mul_mul_mul_comm, ← mul_inv]; congr 1
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
    rw [chi_add]; push_cast; ring
  unfold wd at this
  simp only [this]
  rw [← Finset.mul_sum, mul_left_comm]; push_cast; congr 1
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, av_chi]; unfold wd; congr 1; split_ifs <;> simp
lemma av_mono {F G : Site L → ℝ} (h : ∀ q, F q ≤ G q) : av F ≤ av G := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => h q) (inv_nonneg.mpr Nn_pos.le)
lemma av_add (F G : Site L → ℝ) : av (fun q => F q + G q) = av F + av G := by unfold av; rw [Finset.sum_add_distrib, mul_add]
lemma av_smul (c : ℝ) (F : Site L → ℝ) : av (fun q => c * F q) = c * av F := by unfold av; rw [← Finset.mul_sum]; ring
lemma av_sum {ι : Type*} (s : Finset ι) (F : ι → Site L → ℝ) : av (fun q => ∑ i ∈ s, F i q) = ∑ i ∈ s, av (F i) := by
  unfold av; rw [Finset.sum_comm, Finset.mul_sum]
/-- (i): return probabilities, no wrapping -/
theorem av_pow {m : ℕ} (hm : m < L) : av (fun q : Site L => gam q ^ m) = if m % 2 = 0 then uu (m/2) ^ 2 else 0 := by
  have h := av_joint (e1 L false) (e1 L true) 0 0 m 0
  simp only [pow_zero, mul_one, ← gam_AB] at h
  rw [h]
  have w0 : ∀ i j, wd (0 : Site L) 0 0 i j = 0 := fun i j => by simp [wd]
  have key : ∀ i ∈ Finset.range (m+1), ∀ j ∈ Finset.range (m+1), (wd (e1 L false) (e1 L true) m i j = 0 ↔ i = j ∧ 2 * i = m) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    have e : wd (e1 L false) (e1 L true) m i j = (((((i + j : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod L), (((i:ℤ) - (j:ℤ) : ℤ) : ZMod L)) := by
      unfold wd; ext <;> simp [e1, Nat.cast_sub (show j ≤ m by omega)] <;> ring
    rw [e, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨h1, h2⟩
      have a1 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      have a2 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
      omega
    · rintro ⟨h1, h2⟩
      have a1 : ((i + j : ℕ) : ℤ) - (m : ℤ) = 0 := by omega
      have a2 : (i:ℤ) - (j:ℤ) = 0 := by omega
      rw [a1, a2]; exact ⟨dvd_zero _, dvd_zero _⟩
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, w0, add_zero, Nat.choose_self, mul_one, Nat.choose_zero_right]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [if_congr (key i hi j hj) rfl rfl]]
  split_ifs with hp
  · rw [Finset.sum_eq_single (m/2), Finset.sum_eq_single (m/2), if_pos ⟨rfl, by omega⟩, uu_central, Nat.centralBinom, show 2 * (m/2) = m by omega]
    · have : (4:ℝ)^m = (4^(m/2))^2 := by rw [← pow_mul]; congr 1; omega
      rw [this]; push_cast; field_simp
    · intro j _ hj; rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero], mul_zero]
end Avg
#print axioms av_pow
#print axioms av_joint
end FH.HX
