/-
FH.C_Fin: what is finite or elementary in Part C (the working text.md, l. 951–1387), proved. (C6)/(C7); the partition identity and the exact
cancellation of Step 3 of C.5; Lemma C.6; (C11); Lemma C.7 = (C14), (C15); the two estimates of Lemma C.8; the tree bound and the
weights of Proposition C.10; the last lines of C.12(c); Step 2 of C.13. 
-/
import FH.B_Fin
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Filter Topology
open scoped ENNReal
namespace FH.C
open FH FH.B

/-! ## Lemma C.4 (l. 1028) -/

section C4
variable {T U E : Type*} [Fintype T] [Fintype U] [DecidableEq E]
/-- `j` is the first successful trial on `t` -/
def First {n : ℕ} (a : Fin n → T → E) (A : Fin n → Finset E) (j : Fin n) (t : T) : Prop :=
  a j t ∈ A j ∧ ∀ i < j, a i t ∉ A i
instance {n : ℕ} (a : Fin n → T → E) (A : Fin n → Finset E) (j t) : Decidable (First a A j t) := by unfold First; infer_instance

variable {n : ℕ} (w : T → ℂ) (v : U → ℂ) (a : Fin n → T → E) (d : Fin n → U → E) (A : Fin n → Finset E)
def sj (j : Fin n) (t : T) : ℂ := if First a A j t then w t else 0
noncomputable def Rj (j : Fin n) (e : E) : ℂ := if e ∈ A j then
  (∑ t, if a j t = e then sj w a A j t else 0) / ∑ u, if d j u = e then v u else 0 else 0

/-- (C7) -/
theorem C7 (hD : ∀ j, ∀ e ∈ A j, (∑ u, if d j u = e then v u else 0) ≠ 0) (O : Fin n → E → ℂ) (j : Fin n) :
    ∑ t, sj w a A j t * O j (a j t) = ∑ u, v u * Rj w v a d A j (d j u) * O j (d j u) := by
  classical
  let S : Finset E := A j
  have l : ∑ t, sj w a A j t * O j (a j t) = ∑ e ∈ S, O j e * ∑ t, if a j t = e then sj w a A j t else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : a j t ∈ S
    · rw [Finset.sum_eq_single_of_mem _ h]
      · simp; ring
      · intro e _ hne; simp [Ne.symm hne]
    · have : sj w a A j t = 0 := if_neg fun h' => h h'.1
      rw [this, zero_mul]; symm
      exact Finset.sum_eq_zero fun e _ => by simp
  have r : ∑ u, v u * Rj w v a d A j (d j u) * O j (d j u) =
      ∑ e ∈ S, O j e * (Rj w v a d A j e * ∑ u, if d j u = e then v u else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : d j u ∈ S
    · rw [Finset.sum_eq_single_of_mem _ h]
      · simp; ring
      · intro e _ hne; simp [Ne.symm hne]
    · have : Rj w v a d A j (d j u) = 0 := if_neg h
      rw [this, mul_zero, zero_mul]; symm
      refine Finset.sum_eq_zero fun e he => ?_
      have : d j u ≠ e := fun h' => h (h' ▸ he)
      simp [this]
  rw [l, r]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Rj, if_pos he, div_mul_cancel₀ _ (hD j e he)]

/-- every `t` misses all trials or has exactly one first trial -/
theorem first_sum (t : T) : (if ∀ j, a j t ∉ A j then w t else 0) + ∑ j, sj w a A j t = w t := by
  classical
  by_cases h : ∀ j, a j t ∉ A j
  · rw [if_pos h, Finset.sum_eq_zero, add_zero]
    exact fun j _ => if_neg fun h' => h j h'.1
  · rw [if_neg h, zero_add]
    push_neg at h
    have hne : (Finset.univ.filter fun j => a j t ∈ A j).Nonempty := by
      obtain ⟨j, hj⟩ := h; exact ⟨j, by simpa using hj⟩
    let j₀ := (Finset.univ.filter fun j => a j t ∈ A j).min' hne
    have h0 : a j₀ t ∈ A j₀ := by simpa using (Finset.min'_mem _ hne)
    have hmin : ∀ i, a i t ∈ A i → j₀ ≤ i := fun i hi => Finset.min'_le _ _ (by simpa using hi)
    rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
    · exact if_pos ⟨h0, fun i hi h' => absurd (hmin i h') (not_le.2 hi)⟩
    · intro j _ hj
      refine if_neg fun h' => ?_
      rcases lt_or_gt_of_ne hj with h1 | h1
      · exact absurd (hmin j h'.1) (not_le.2 h1)
      · exact h'.2 j₀ h1 h0

/-- **Lemma C.4, (C6)** -/
theorem C_4 (hD : ∀ j, ∀ e ∈ A j, (∑ u, if d j u = e then v u else 0) ≠ 0) (X : T → ℂ) (Y : U → ℂ) (O : Fin n → E → ℂ) :
    ∑ t, w t * X t - ∑ u, v u * Y u * ∑ j, Rj w v a d A j (d j u) =
      (∑ t, if ∀ j, a j t ∉ A j then w t * X t else 0) + ∑ j, ∑ t, sj w a A j t * (X t - O j (a j t)) -
        ∑ j, ∑ u, v u * Rj w v a d A j (d j u) * (Y u - O j (d j u)) := by
  classical
  have h1 : ∑ t, w t * X t = (∑ t, if ∀ j, a j t ∉ A j then w t * X t else 0) + ∑ j, ∑ t, sj w a A j t * X t := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]
    conv_lhs => rw [← first_sum w a A t]
    rw [add_mul, ite_mul, zero_mul]
  have h2 : ∑ u, v u * Y u * ∑ j, Rj w v a d A j (d j u) = ∑ j, ∑ u, v u * Rj w v a d A j (d j u) * Y u := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h3 : ∑ j, ∑ t, sj w a A j t * O j (a j t) = ∑ j, ∑ u, v u * Rj w v a d A j (d j u) * O j (d j u) :=
    Finset.sum_congr rfl fun j _ => C7 w v a d A hD O j
  rw [h3]; ring
end C4

/-! ## C.5: algebra of Step 3 -/

/-- `1 = ∑_i I_i ∏_{l<i}(1-I_l) + 1[no I_i = 1]` for `I_i ∈ {0,1}`; here with values in a commutative ring, any `I`. -/
theorem partition_one {R : Type*} [CommRing R] (I : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range n, I i * ∏ l ∈ Finset.range i, (1 - I l) + ∏ l ∈ Finset.range n, (1 - I l) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.prod_range_succ]; linear_combination ih

/-- **The two alternatives of a raw singleton equal kinds 3, 4 and 5 plus the terms that cancel** (l. 1093). `f` true coefficient,
`G i = G_{A,i}`, `x i = e^{-V_{Q_i}}`. The bracket on the right is what the exterior integration kills, term by term. -/
theorem singleton_split {R : Type*} [CommRing R] (f : R) (I G x : ℕ → R) (n : ℕ) :
    f = f * ∏ l ∈ Finset.range n, (1 - I l) + f * ∑ i ∈ Finset.range n, I i * (∏ l ∈ Finset.range i, (1 - I l)) * (1 - x i) +
      ∑ i ∈ Finset.range n, f * (I i * ∏ l ∈ Finset.range i, (1 - I l)) * x i ∧
    -∑ i ∈ Finset.range n, G i = -∑ i ∈ Finset.range n, G i * (1 - x i) - ∑ i ∈ Finset.range n, G i * x i := by
  constructor
  · have h := partition_one I n
    calc f = f * (∑ i ∈ Finset.range n, I i * ∏ l ∈ Finset.range i, (1 - I l) + ∏ l ∈ Finset.range n, (1 - I l)) := by rw [h, mul_one]
      _ = _ := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_comm, add_assoc, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← neg_add', ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Exact cancellation at an admitted exterior** (l. 1105), with integrals: the same outer factor `O(e)`, the ratio `N/D` read at
the exterior record, `D ≠ 0`. The dummy interior integral of `O·(N/D)·e^{U[Q]}` is `O·N`. -/
theorem ratio_cancel {X : Type*} [MeasurableSpace X] (μ : Measure X) (O N : ℂ) (u : X → ℂ) (hD : ∫ x, u x ∂μ ≠ 0) :
    O * N - ∫ x, O * (N / ∫ y, u y ∂μ) * u x ∂μ = 0 := by
  rw [integral_const_mul, mul_assoc, div_mul_cancel₀ _ hD, sub_self]

/-! ## Constants of C.4 and Lemma C.6 -/

/-- constants of C.4 used in the geometry; `b_* = 1/200`, `θ_* = 1/8` -/
structure GeoConst (Cv ϱ K : ℝ) : Prop where
  v : 1 ≤ Cv
  k : 1 ≤ K
  r1 : 134 * 200 ≤ ϱ
  r2 : K ≤ ϱ
  r3 : 2 * (2 * Cv * 33 ^ 3) ≤ ϱ ^ 3

theorem rho32 {ϱ : ℝ} (h : 134 * 200 ≤ ϱ) : 8 ≤ ϱ ^ (3 / 2 : ℝ) := by
  calc (8 : ℝ) = 4 ^ (3 / 2 : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)

/-- **Lemma C.6, one step**, in numbers. `D, S, Φ` = diameter, volume, `∑ r_i^{3/2}` of a new label; `m` its new integer;
`m₀ = ∑ m_p` over its particles. Hypotheses = the per-particle bounds of the proof. `M = m/W`. -/
theorem C_6_step {Cv ϱ K : ℝ} (h : GeoConst Cv ϱ K) {R W m₀ m D S F : ℝ} (hR : 1 ≤ R) (hW : 1 ≤ W) (h0 : 0 ≤ m₀) (hm : m₀ ≤ m)
    (hD : D ≤ 67 * R * m₀ / W) (hS : S ≤ 2 * Cv * 33 ^ 3 * R ^ 3 * m₀ / W) (hF : F ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * m₀ / W) :
    D ≤ 1 / 200 * (ϱ * R) * (m / (2 * W)) ∧ S ≤ (ϱ * R) ^ 3 * (m / (2 * W)) ∧
    F ≤ 1 / 8 * (ϱ * R) ^ (3 / 2 : ℝ) * (m / (2 * W)) := by
  have hW0 : 0 < W := by linarith
  have a : m₀ / W ≤ m / W := by gcongr
  have a0 : 0 ≤ m₀ / W := by positivity
  have e : m / (2 * W) = m / W / 2 := by rw [mul_comm, div_div]
  have hϱ : 0 < ϱ := by linarith [h.r1]
  rw [e]
  refine ⟨hD.trans ?_, hS.trans ?_, hF.trans ?_⟩
  · rw [mul_div_assoc]
    have : 67 * R ≤ 1 / 200 * (ϱ * R) / 2 := by nlinarith [h.r1]
    calc 67 * R * (m₀ / W) ≤ (1 / 200 * (ϱ * R) / 2) * (m / W) := mul_le_mul this a a0 (by positivity)
      _ = _ := by ring
  · rw [mul_div_assoc]
    have : 2 * Cv * 33 ^ 3 * R ^ 3 ≤ (ϱ * R) ^ 3 / 2 := by rw [mul_pow]; nlinarith [h.r3, pow_pos (show 0 < R by linarith) 3]
    calc _ ≤ ((ϱ * R) ^ 3 / 2) * (m / W) := mul_le_mul this a a0 (by positivity)
      _ = _ := by ring
  · rw [mul_div_assoc, Real.mul_rpow hϱ.le (by linarith)]
    have h1 := rho32 h.r1
    have h2 : 0 < R ^ (3 / 2 : ℝ) := by positivity
    calc _ ≤ (1 / 8 * (ϱ ^ (3 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) / 2) * (m / W) := mul_le_mul (by nlinarith) a a0 (by positivity)
      _ = _ := by ring

/-- failed singleton: its one flag `r = R` fits the budget `θ_* (ϱR)^{3/2} m/W'` as `m ≥ W'` -/
theorem C_6_failed {ϱ R M : ℝ} (h : 134 * 200 ≤ ϱ) (hR : 1 ≤ R) (hM : 1 ≤ M) :
    R ^ (3 / 2 : ℝ) ≤ 1 / 8 * (ϱ * R) ^ (3 / 2 : ℝ) * M := by
  rw [Real.mul_rpow (by linarith) (by linarith)]
  have h1 := rho32 h
  have h2 : 0 < R ^ (3 / 2 : ℝ) := by positivity
  nlinarith [mul_pos (show (0 : ℝ) < ϱ ^ (3 / 2 : ℝ) by linarith) h2]

/-- eligible labels (`m < 2W`): diameter `< R/100`; old flag radii `≤ R/K`; `∑ r^{3/2} ≤ R^{3/2}/4` -/
theorem C_6_eligible {ϱ K R W m D F : ℝ} (hK : 0 < K) (hR : 0 < R) (hW : 0 < W) (hϱ : K ≤ ϱ) (hm : m < 2 * W)
    (hD : D ≤ 1 / 200 * R * (m / W)) (hF : F ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * (m / W)) :
    D ≤ R / 100 ∧ R / ϱ ≤ R / K ∧ F ≤ R ^ (3 / 2 : ℝ) / 4 := by
  have a : m / W ≤ 2 := by rw [div_le_iff₀ hW]; linarith
  have h2 : 0 < R ^ (3 / 2 : ℝ) := by positivity
  exact ⟨hD.trans (by nlinarith), div_le_div_of_nonneg_left hR.le hK hϱ, hF.trans (by nlinarith)⟩

/-- **Integers**: kinds 1 and 3–5 have `m' ≥ 2W`; a label is ineligible iff `m ≥ 2W = W_{j+1}` -/
theorem C_6_integers {n : ℕ} (W : ℕ) (m : Fin n → ℕ) (hn : 2 ≤ n) (h : ∀ i, W ≤ m i) : 2 * W ≤ ∑ i, m i := by
  calc 2 * W ≤ n * W := by gcongr
    _ = ∑ _i : Fin n, W := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

/-! ## (C11) -/

/-- `∑_k 2^{-k}(log(2R) + k log ϱ) = 2 log(2ϱR)` (l. 1147) -/
theorem sum_C11 (x y : ℝ) : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * (x + k * y)) (2 * (x + y)) := by
  have h1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 := by
    have := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num); norm_num at this ⊢; exact this
  have h2 : HasSum (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num); norm_num at this ⊢; exact this
  have := (h1.mul_left x).add (h2.mul_left y)
  convert this using 1
  · funext k; ring
  · ring

/-- **(C11), bounds of `λ_j W_j`**: `R_j = R₀ϱ^j`, `W_j = 2^j`, `λ_j = 1 + R₀^ν + ∑_{i≥j} C_P log(2R_i)/W_i`. Uses `ϱ^ν ≤ 2`. -/
theorem C11_bounds {R₀ ϱ ν CP : ℝ} (hR : 1 ≤ R₀) (hϱ : 1 ≤ ϱ) (hν : ϱ ^ ν ≤ 2) (hC : 0 ≤ CP) (j : ℕ) :
    let R := fun i : ℕ => R₀ * ϱ ^ i
    let lamb := 1 + R₀ ^ ν + ∑' k : ℕ, CP * Real.log (2 * R (j + k)) / 2 ^ (j + k)
    Summable (fun k : ℕ => CP * Real.log (2 * R (j + k)) / 2 ^ (j + k)) ∧
    R j ^ ν ≤ lamb * 2 ^ j ∧ lamb * 2 ^ j = (1 + R₀ ^ ν) * 2 ^ j + 2 * CP * Real.log (2 * ϱ * R j) := by
  intro R lamb
  have p1 : 0 < R₀ := by linarith
  have p2 : 0 < ϱ := by linarith
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  have hlog : ∀ k, Real.log (2 * R (j + k)) = Real.log (2 * R j) + k * Real.log ϱ := by
    intro k
    simp only [R]
    rw [pow_add, show 2 * (R₀ * (ϱ ^ j * ϱ ^ k)) = 2 * (R₀ * ϱ ^ j) * ϱ ^ k by ring, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hs := (sum_C11 (Real.log (2 * R j)) (Real.log ϱ)).mul_left (CP / 2 ^ j)
  have e : (fun k : ℕ => CP / 2 ^ j * ((1 / 2 : ℝ) ^ k * (Real.log (2 * R j) + k * Real.log ϱ))) =
      fun k => CP * Real.log (2 * R (j + k)) / 2 ^ (j + k) := by
    funext k; rw [hlog, pow_add, one_div, inv_pow]; field_simp
  rw [e] at hs
  have hl : Real.log (2 * R j) + Real.log ϱ = Real.log (2 * ϱ * R j) := by
    rw [← Real.log_mul (by simp only [R]; positivity) (by positivity)]; congr 1; ring
  rw [hl] at hs
  have ev : lamb * 2 ^ j = (1 + R₀ ^ ν) * 2 ^ j + 2 * CP * Real.log (2 * ϱ * R j) := by
    simp only [lamb]; rw [hs.tsum_eq]; field_simp
  refine ⟨hs.summable, ?_, ev⟩
  rw [ev]
  have h1 : R j ^ ν ≤ R₀ ^ ν * 2 ^ j := by
    simp only [R]
    rw [Real.mul_rpow p1.le (by positivity), ← Real.rpow_natCast ϱ j, ← Real.rpow_mul p2.le, mul_comm (j : ℝ), Real.rpow_mul p2.le,
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hν j) (by positivity)
  have h2 : 0 ≤ Real.log (2 * ϱ * R j) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ R j := by simp only [R]; exact one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hϱ)
    nlinarith [mul_le_mul hϱ this zero_le_one p2.le]
  nlinarith [mul_nonneg hC h2]

/-! ## Lemma C.7 -/

/-- **(C14)** from (C12) (`h0`) and the norm bound divided by (C13) (`h1`), by Hölder. `ν` = the positive measure
`μ^Q_G(·|e) e^{U[Q]} ∏ 1_{F_i}`; `K` = number of ordinary moves; `Z = D(e)`; `x = C_cl k - c_cl ∑ r^{3/2}`; `y = C_♯ s³`. -/
theorem C_7 {X : Type*} [MeasurableSpace X] (ν : Measure X) {K : X → ℝ} (hK : Measurable K) {Z : ℝ≥0∞} {x y θ : ℝ}
    (h0 : ν Set.univ ≤ Z * er (Real.exp x)) (h1 : ∫⁻ ω, er (Real.exp (K ω)) ∂ν ≤ Z * er (Real.exp y)) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    ∫⁻ ω, er (Real.exp (θ * K ω)) ∂ν ≤ Z * er (Real.exp ((1 - θ) * x + θ * y)) := by
  have e : ∀ u : ℝ, ∀ v : ℝ, er (Real.exp (v * u)) = er (Real.exp u) ^ v := fun u v => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
  have hm : Measurable fun ω => er (Real.exp (K ω)) := (Real.measurable_exp.comp hK).ennreal_ofReal
  have H := ENNReal.lintegral_mul_norm_pow_le (μ := ν) (f := fun _ => 1) (g := fun ω => er (Real.exp (K ω)))
    aemeasurable_const hm.aemeasurable (p := 1 - θ) (q := θ) (by linarith) t0 (by ring)
  simp only [ENNReal.one_rpow, one_mul, lintegral_const] at H
  simp_rw [e _ θ]
  refine H.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h0 (by linarith)) (ENNReal.rpow_le_rpow h1 t0)).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ t0, ← e, ← e]
  have hz : Z ^ (1 - θ) * Z ^ θ = Z := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) t0]; simp
  calc _ = (Z ^ (1 - θ) * Z ^ θ) * (er (Real.exp ((1 - θ) * x)) * er (Real.exp (θ * y))) := by ring
    _ = _ := by rw [hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- **(C15)**, the count split, `C₀ = 2(C' + C_♯)`; `v = s³ ≥ 0` -/
theorem C_15 {X : Type*} [MeasurableSpace X] (ν : Measure X) {K : X → ℝ} (hK : Measurable K) {Z : ℝ≥0∞} {C' Cs v k : ℝ}
    (hk : 0 ≤ k) (hC : 0 ≤ Cs) (h1 : ∫⁻ ω, er (Real.exp (K ω)) ∂ν ≤ Z * er (Real.exp (Cs * v))) :
    ∫⁻ ω in {ω | 2 * (C' + Cs) * (v + k) < K ω}, er (Real.exp (K ω / 2)) ∂ν ≤ Z * er (Real.exp (-(C' * (v + k)))) := by
  have hS : MeasurableSet {ω | 2 * (C' + Cs) * (v + k) < K ω} := measurableSet_lt measurable_const hK
  calc _ ≤ ∫⁻ ω in {ω | 2 * (C' + Cs) * (v + k) < K ω}, er (Real.exp (-((C' + Cs) * (v + k)))) * er (Real.exp (K ω)) ∂ν := by
        refine setLIntegral_mono' hS fun ω hω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : 2 * (C' + Cs) * (v + k) < K ω := hω
        linarith
    _ ≤ ∫⁻ ω, er (Real.exp (-((C' + Cs) * (v + k)))) * er (Real.exp (K ω)) ∂ν := setLIntegral_le_lintegral _ _
    _ = er (Real.exp (-((C' + Cs) * (v + k)))) * ∫⁻ ω, er (Real.exp (K ω)) ∂ν := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ er (Real.exp (-((C' + Cs) * (v + k)))) * (Z * er (Real.exp (Cs * v))) := mul_le_mul_left' h1 _
    _ = Z * (er (Real.exp (-((C' + Cs) * (v + k)))) * er (Real.exp (Cs * v))) := by ring
    _ ≤ _ := by
        refine mul_le_mul_left' ?_ _
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hC hk]))

/-! ## Lemma C.8, numbers -/

/-- the exponent in (C16): `|y| ≤ c_* R^{-10}`, `s ≤ 2R`; both estimates follow once `16 C₅(1+C_♯) c_* ≤ 2/5·R⁷` -/
theorem C_8_small {C5 Cs cst R s y : ℝ} (h5 : 0 ≤ C5) (hs : 0 ≤ Cs) (hR : 1 ≤ R) (s0 : 0 ≤ s) (s1 : s ≤ 2 * R) (hy0 : 0 ≤ y)
    (hy : y ≤ cst / R ^ 10) (hR0 : 16 * C5 * (1 + Cs) * cst ≤ 2 / 5 * R ^ 7) :
    Real.exp (2 * C5 * y * (1 + Cs) * s ^ 3) - 1 ≤ 1 / 2 := by
  have R0 : 0 < R := by linarith
  have h1 : y * s ^ 3 ≤ 8 * cst / R ^ 7 := by
    calc y * s ^ 3 ≤ cst / R ^ 10 * (2 * R) ^ 3 := mul_le_mul hy (pow_le_pow_left₀ s0 s1 3) (by positivity) (hy0.trans hy)
      _ = _ := by field_simp; ring
  have h2 : 2 * C5 * y * (1 + Cs) * s ^ 3 ≤ 2 / 5 := by
    have h3 : 2 * C5 * (1 + Cs) * (y * s ^ 3) ≤ 2 * C5 * (1 + Cs) * (8 * cst / R ^ 7) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 2 * C5 * (1 + Cs) * (8 * cst / R ^ 7) ≤ 2 / 5 := by
      rw [show 2 * C5 * (1 + Cs) * (8 * cst / R ^ 7) = 16 * C5 * (1 + Cs) * cst / R ^ 7 by ring, div_le_iff₀ (by positivity)]; exact hR0
    calc _ = 2 * C5 * (1 + Cs) * (y * s ^ 3) := by ring
      _ ≤ _ := h3.trans h4
  have h6 : Real.exp (2 / 5) ≤ 3 / 2 := by
    have := Real.exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
  linarith [Real.exp_le_exp.2 h2]

/-- **(C16), `|G_{A,i}| ≤ 3 b_A`** from the two estimates `|N| ≤ (3/2) b D₀`, `|D/D₀ - 1| ≤ 1/2` -/
theorem C_16 {N D : ℂ} {D0 b : ℝ} (hD : 0 < D0) (h1 : ‖D / D0 - 1‖ ≤ 1 / 2) (h2 : ‖N‖ ≤ 3 / 2 * b * D0) (hb : 0 ≤ b) :
    D ≠ 0 ∧ ‖N / D‖ ≤ 3 * b := by
  have h3 : 1 / 2 ≤ ‖D / D0‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - D / D0)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
  have h4 : D0 / 2 ≤ ‖D‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le, le_div_iff₀ hD] at h3; linarith
  have h5 : 0 < ‖D‖ := by linarith
  refine ⟨norm_pos_iff.1 h5, ?_⟩
  rw [norm_div, div_le_iff₀ h5]
  nlinarith

/-- summing over `n ≤ 2R⁶` trials -/
theorem C_16_sum {n : ℕ} {R b : ℝ} (G : Fin n → ℂ) (h : ∀ i, ‖G i‖ ≤ 3 * b) (hb : 0 ≤ b) (hn : (n : ℝ) ≤ 2 * R ^ 6) :
    ‖∑ i, G i‖ ≤ 6 * R ^ 6 * b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-! ## Proposition C.10 -/

/-- the recursion for rooted trees of height at most `h` -/
noncomputable def treeW {P : Type*} [Fintype P] (adj : P → P → Prop) [DecidableRel adj] (ζ : P → ℝ) : ℕ → P → ℝ
  | 0, _ => 1
  | h + 1, p => Real.exp (∑ q, if adj q p then ζ q * treeW adj ζ h q else 0)

/-- **`𝒯_h(p) ≤ e^{α(p)}`** from (C20) -/
theorem tree_bound {P : Type*} [Fintype P] (adj : P → P → Prop) [DecidableRel adj] {ζ α : P → ℝ} (h0 : ∀ q, 0 ≤ ζ q)
    (ha : ∀ p, 0 ≤ α p) (h20 : ∀ p, (∑ q, if adj q p then ζ q * Real.exp (α q) else 0) ≤ α p) :
    ∀ h p, treeW adj ζ h p ≤ Real.exp (α p)
  | 0, p => Real.one_le_exp (ha p)
  | h + 1, p => Real.exp_le_exp.2 ((Finset.sum_le_sum fun q _ => by
      split
      · exact mul_le_mul_of_nonneg_left (tree_bound adj h0 ha h20 h q) (h0 q)
      · exact le_rfl).trans (h20 p))

/-- (C20) in numbers: `|S̃_p| ≤ C_v' R³ m/W`, the sup in (C19) is `≤ R^{-50}`; needs only `C_v' ≤ R^{47}`, `log(2R) ≥ 1`, `C_P ≥ 2` -/
theorem C20_num {Cv' R W m CP : ℝ} (hR : 1 ≤ R) (hW : 0 < W) (hm : 0 ≤ m) (hC : 2 ≤ CP) (hv : Cv' ≤ R ^ 47) (hl : 1 ≤ Real.log (2 * R)) :
    Cv' * R ^ 3 * m / W * (1 / R ^ 50) ≤ CP * Real.log (2 * R) / W * m / 2 := by
  have R0 : 0 < R := by linarith
  have h1 : Cv' * R ^ 3 * (1 / R ^ 50) ≤ 1 := by
    rw [show Cv' * R ^ 3 * (1 / R ^ 50) = Cv' / R ^ 47 by field_simp]
    exact (div_le_one (by positivity)).2 hv
  have h2 : 1 ≤ CP * Real.log (2 * R) / 2 := by nlinarith
  have h3 : 0 ≤ m / W := by positivity
  calc _ = Cv' * R ^ 3 * (1 / R ^ 50) * (m / W) := by ring
    _ ≤ CP * Real.log (2 * R) / 2 * (m / W) := mul_le_mul_of_nonneg_right (h1.trans h2) h3
    _ = _ := by ring

/-- residuals: `ε'_j e^{λ' W} = C R^{12} (2R)^{-C_P} ≤ 1`, with `λ' = λ - Δ`, `Δ W = C_P log(2R)`. Threshold `R ≥ C`, `C_P ≥ 13`. -/
theorem residual_pay {C R W lamb CP : ℝ} (hR : 1 ≤ R) (hC : C ≤ R) (hP : 13 ≤ CP) (hW : 0 < W) :
    C * R ^ 12 * Real.exp (-(lamb * W)) * Real.exp ((lamb - CP * Real.log (2 * R) / W) * W) ≤ 1 := by
  have R0 : 0 < R := by linarith
  rw [mul_assoc, ← Real.exp_add]
  have e : -(lamb * W) + (lamb - CP * Real.log (2 * R) / W) * W = -(CP * Real.log (2 * R)) := by field_simp; ring
  rw [e]
  have h1 : Real.exp (-(CP * Real.log (2 * R))) ≤ 1 / R ^ 13 := by
    have : Real.log R ≤ Real.log (2 * R) := Real.log_le_log R0 (by linarith)
    have hl : 0 ≤ Real.log R := Real.log_nonneg hR
    calc _ ≤ Real.exp (-(13 * Real.log R)) := Real.exp_le_exp.2 (by nlinarith)
      _ = _ := by rw [Real.exp_neg, one_div]; congr 1; rw [show (13 : ℝ) * Real.log R = ((13 : ℕ) : ℝ) * Real.log R by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  by_cases hc : C ≤ 0
  · have : C * R ^ 12 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by positivity)
    exact (mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos _).le).trans zero_le_one
  · push_neg at hc
    calc _ ≤ C * R ^ 12 * (1 / R ^ 13) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C / R := by field_simp
      _ ≤ 1 := (div_le_one R0).2 hC

/-- **Failed singletons** (l. 1225): with the old flags `F ≤ R^{3/2}/4`, and `λ'W ≤ (c₀/2) R^{3/2}`, the weighted value of the new label
is at most that of the old one. -/
theorem failed_pay {c₀ A F X y : ℝ} (hA : 0 ≤ A) (hc : 0 ≤ c₀) (hF : F ≤ X / 4) (hy : y ≤ c₀ / 2 * X) (hX : 0 ≤ X) :
    A * Real.exp (-(c₀ * X)) * Real.exp y ≤ A * Real.exp (-(c₀ * F)) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  nlinarith [mul_nonneg hc hX, mul_le_mul_of_nonneg_left hF hc]

/-! ## C.12(c) and C.13, Step 2 -/

/-- `|1 + ihv| ≤ e^{2h²}` for real `h, v`, `|v| ≤ 2` -/
theorem factor_S1 (h v : ℝ) (hv : |v| ≤ 2) : ‖(1 : ℂ) + Complex.I * h * v‖ ≤ Real.exp (2 * h ^ 2) := by
  have e : ‖(1 : ℂ) + Complex.I * h * v‖ ^ 2 = 1 + (h * v) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h1 : (h * v) ^ 2 ≤ 4 * h ^ 2 := by
    have : v ^ 2 ≤ 4 := by have := sq_le_sq' (by linarith [abs_le.1 hv]) (abs_le.1 hv).2; linarith
    rw [mul_pow]; nlinarith [sq_nonneg h]
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [e, ← Real.exp_nat_mul]
  have := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (2 * h ^ 2))
  push_cast at this ⊢; linarith

/-- `Z(0) ≥ Z^Φ(2-e^η) ≥ Z^Φ e^{-2η}` for `0 ≤ η ≤ 1/4` -/
theorem S1_eta {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 4) : Real.exp (-(2 * η)) ≤ 2 - Real.exp η := by
  have a : Real.exp η ≤ 1 / (1 - η) := by
    rw [le_div_iff₀ (by linarith)]
    have := Real.add_one_le_exp (-η)
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have b : Real.exp (-(2 * η)) ≤ 1 / (1 + 2 * η) := by
    rw [Real.exp_neg, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [Real.add_one_le_exp (2 * η)])
  have c : 1 / (1 + 2 * η) + 1 / (1 - η) ≤ 2 := by
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
    nlinarith
  linarith

/-- powers of `log(2+D)` are below powers of `D` -/
theorem log_small (M₀ : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ D : ℝ in atTop, 2 * (Real.log (2 + D)) ^ M₀ ≤ D ^ c := by
  have h1 := (isLittleO_log_rpow_rpow_atTop M₀ hc).def (show (0 : ℝ) < 1 / (2 * 2 ^ c) by positivity)
  have h2 : Tendsto (fun D : ℝ => 2 + D) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  filter_upwards [h2.eventually h1, eventually_ge_atTop (2 : ℝ)] with D hD h3
  have l0 : 0 ≤ Real.log (2 + D) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hD
  have h4 : (2 + D) ^ c ≤ 2 ^ c * D ^ c := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]; exact Real.rpow_le_rpow (by linarith) (by linarith) hc.le
  have p : (0 : ℝ) < 2 ^ c := by positivity
  calc 2 * Real.log (2 + D) ^ M₀ ≤ 2 * (1 / (2 * 2 ^ c) * (2 + D) ^ c) := by linarith
    _ ≤ 2 * (1 / (2 * 2 ^ c) * (2 ^ c * D ^ c)) := by gcongr
    _ = D ^ c := by field_simp

/-- **C.13, Step 2**: for `D ≥ D(χ, M₀, γ, θ₁, p₁)`, every rate `g ≤ e^{-D^χ}` (`H ≥ D^χ`, `H = ∞` included) and every side
`1 ≤ s ≤ 2(log(2+D))^{M₀}` one has `a_s(H) = s^{-γ}` and `s` is not screened. So the numbers `m_r`, the tests and apertures agree at the two rates. -/
theorem C_13_step2 {P : Params} (hP : ExpOk P) {χ : ℝ} (hχ : 0 < χ) (M₀ : ℝ) :
    ∀ᶠ D : ℝ in atTop, ∀ (H : ℝ≥0∞) (s : ℝ), er (D ^ χ) ≤ H → 1 ≤ s → s ≤ 2 * (Real.log (2 + D)) ^ M₀ →
      amp P H s = s ^ (-P.γ) ∧ ¬ Screened P H s := by
  have hξ : 0 < P.ξ₁ := div_pos hP.th.1 hP.p0
  have hp := hP.p0; have hγ := hP.g0
  filter_upwards [log_small M₀ (show 0 < χ * P.p₁ / P.γ by positivity), log_small M₀ (show 0 < χ / (2 * P.ξ₁) by positivity),
    eventually_gt_atTop (1 : ℝ)] with D h1 h2 hD H s hH s1 s2
  have D0 : 0 < D := by linarith
  have s0 : 0 < s := by linarith
  constructor
  · unfold amp
    refine max_eq_left ((min_le_right _ _).trans ?_)
    by_cases ht : H = ⊤
    · rw [ht, ENNReal.top_rpow_of_neg (by linarith)]; simp; positivity
    have a1 : D ^ χ ≤ H.toReal := by
      have := ENNReal.toReal_mono ht hH; rwa [ENNReal.toReal_ofReal (by positivity)] at this
    rw [← ENNReal.toReal_rpow]
    have a2 : s ^ P.γ ≤ (D ^ χ) ^ P.p₁ := by
      calc s ^ P.γ ≤ (D ^ (χ * P.p₁ / P.γ)) ^ P.γ := Real.rpow_le_rpow s0.le (s2.trans h1) hγ.le
        _ = _ := by rw [← Real.rpow_mul D0.le, ← Real.rpow_mul D0.le]; congr 1; field_simp
    calc H.toReal ^ (-P.p₁) ≤ (D ^ χ) ^ (-P.p₁) := Real.rpow_le_rpow_of_nonpos (by positivity) a1 (by linarith)
      _ = ((D ^ χ) ^ P.p₁)⁻¹ := Real.rpow_neg (by positivity) _
      _ ≤ (s ^ P.γ)⁻¹ := inv_anti₀ (by positivity) a2
      _ = _ := (Real.rpow_neg s0.le _).symm
  · intro hS
    have b1 : s ^ P.ξ₁ ≤ D ^ (χ / 2) := by
      calc s ^ P.ξ₁ ≤ (D ^ (χ / (2 * P.ξ₁))) ^ P.ξ₁ := Real.rpow_le_rpow s0.le (s2.trans h2) hξ.le
        _ = _ := by rw [← Real.rpow_mul D0.le]; congr 1; field_simp
    have b2 : D ^ (χ / 2) < D ^ χ := Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
    have b3 := hH.trans (hS.trans (ENNReal.ofReal_le_ofReal b1))
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at b3
    linarith

/-- (LC) at `g = 0` from B.10(2) (l. 1155): `d ≤ 1/20`, location within `4` of the ends, margin `s/6`: edges are at depth `3ds`, flags at `ds`. -/
theorem LC_depth {d s : ℝ} (hd : d ≤ 1 / 20) (hs : 240 ≤ s) : 3 * d * s ≤ s / 6 - 4 ∧ d * s ≤ s / 6 := by
  constructor <;> nlinarith

/-- geometry of a trial (l. 1050): with shift at most `u/4`, `diam S_A ≤ R/50` so `S_A ⊂ B(a, R/20)` -/
theorem trial_margin {u R C : ℝ} (hu : R ≤ u) (hR : 30 * C ≤ R) : u / 6 ≤ u / 4 - R / 20 - C := by linarith

#print axioms C_4
#print axioms singleton_split
#print axioms C_6_step
#print axioms C11_bounds
#print axioms C_7
#print axioms C_15
#print axioms tree_bound
#print axioms C_13_step2
end FH.C
