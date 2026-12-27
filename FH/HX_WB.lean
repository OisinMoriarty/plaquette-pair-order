/-
FH.HX_WB: Lemma E.12, part 2: item 4 for fields `RT`; the face values of one layer field `W_i`: divergence, boundary values, energy, support. No axioms, no `sorry`.
-/
import FH.HX_WA
import FH.E_Stmt1
import Mathlib.Analysis.Calculus.Deriv.Pow
open MeasureTheory Filter Topology
open scoped ENNReal Interval
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FHE

/-! ## item 4 -/
/-- `U` is a field `RT n φ` on the open cells of level `n` -/
def PL (n : ℕ) (U : V → V) : Prop := ∃ φ, ∀ (k : Cx n), ∀ x ∈ cell n k, U x = RT n φ x
lemma PL.add {n U U'} (h : PL n U) (h' : PL n U') : PL n fun x => U x + U' x := by
  obtain ⟨φ, h⟩ := h; obtain ⟨φ', h'⟩ := h'
  refine ⟨fun i k => 1 * φ i k + φ' i k, fun k x hx => ?_⟩
  show U x + U' x = _
  rw [RT_lin, one_smul, h k x hx, h' k x hx]
/-- refinement of face values -/
def rf (φ : Fin 3 → (Fin 3 → ℕ) → ℝ) (i : Fin 3) (k : Fin 3 → ℕ) : ℝ := if k i % 2 = 0 then φ i (fun j => k j / 2) else (φ i (fun j => k j / 2) + φ i (up (fun j => k j / 2) i)) / 2
lemma PL.succ {n U} (h : PL n U) : PL (n + 1) U := by
  obtain ⟨φ, h⟩ := h
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have pw : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  have pw' : (2:ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
  refine ⟨rf φ, fun k x hx => ?_⟩
  let k' : Cx n := fun i => ⟨(k i : ℕ) / 2, by have := (k i).2.trans_eq pw; omega⟩
  have hx' : x ∈ cell n k' := fun i => by
    obtain ⟨a, b⟩ := hx i
    have q : (k i : ℕ) = 2 * ((k i : ℕ) / 2) + (k i : ℕ) % 2 := (Nat.div_add_mod _ _).symm
    have q' : ((k i : ℕ) : ℝ) = 2 * (((k i : ℕ) / 2 : ℕ) : ℝ) + (((k i : ℕ) % 2 : ℕ) : ℝ) := by exact_mod_cast q
    have m1 : (((k i : ℕ) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
    have m0 : (0:ℝ) ≤ (((k i : ℕ) % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [pw', div_lt_iff₀ (by positivity)] at a; rw [pw', lt_div_iff₀ (by positivity)] at b
    refine ⟨?_, ?_⟩
    · show (((k i : ℕ) / 2 : ℕ) : ℝ) / 2 ^ n < x i; rw [div_lt_iff₀ pn]; nlinarith
    · show x i < (((k i : ℕ) / 2 : ℕ) + 1 : ℝ) / 2 ^ n; rw [lt_div_iff₀ pn]; nlinarith
  rw [h k' x hx']
  funext i
  unfold RT
  rw [PW_in hx', PW_in hx]
  have uu : (fun j => up (fun j => (k j : ℕ)) i j / 2) = if (k i : ℕ) % 2 = 0 then (fun j => (k' j : ℕ)) else up (fun j => (k' j : ℕ)) i := by
    split_ifs with p
    · funext j; unfold up; rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; show ((k j : ℕ) + 1) / 2 = (k j : ℕ) / 2; omega
      · rw [Function.update_of_ne hj]
    · funext j; unfold up; rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]; show ((k j : ℕ) + 1) / 2 = (k j : ℕ) / 2 + 1; omega
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have ui : up (fun j => (k j : ℕ)) i i = (k i : ℕ) + 1 := Function.update_self ..
  have kk : (fun j => (k j : ℕ) / 2) = fun j => (k' j : ℕ) := rfl
  have q : (k i : ℕ) = 2 * (k' i : ℕ) + (k i : ℕ) % 2 := (Nat.div_add_mod _ _).symm
  rcases Nat.mod_two_eq_zero_or_one (k i : ℕ) with p | p
  · have q' : ((k i : ℕ) : ℝ) = 2 * ((k' i : ℕ) : ℝ) := by rw [p] at q; exact_mod_cast q
    have e1 : rf φ i (fun j => k j) = φ i fun j => k' j := by unfold rf; rw [if_pos p]
    have e2 : rf φ i (up (fun j => k j) i) = (φ i (fun j => k' j) + φ i (up (fun j => k' j) i)) / 2 := by
      unfold rf; rw [if_neg (by rw [ui]; omega), uu, if_pos p]
    rw [e1, e2, q', pw']; ring
  · have q' : ((k i : ℕ) : ℝ) = 2 * ((k' i : ℕ) : ℝ) + 1 := by rw [p] at q; exact_mod_cast q
    have e1 : rf φ i (fun j => k j) = (φ i (fun j => k' j) + φ i (up (fun j => k' j) i)) / 2 := by unfold rf; rw [if_neg (show ¬(k i : ℕ) % 2 = 0 by omega)]
    have e2 : rf φ i (up (fun j => k j) i) = φ i (up (fun j => k' j) i) := by
      unfold rf; rw [if_pos (by rw [ui]; omega), uu, if_neg (by omega)]
    rw [e1, e2, q', pw']; ring
lemma PL.mono {m n U} (h : PL m U) (hn : m ≤ n) : PL n U := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.succ
/-- the integral of the square of an affine function over a cell -/
lemma aff_sq (n) (k : Cx n) (i : Fin 3) (A B : ℝ) : ((2:ℝ) ^ n)⁻¹ ^ 3 * max |A + B * (((k i : ℕ) : ℝ) / 2 ^ n)| |A + B * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n)| ^ 2 ≤ 4 * ∫ x in cell n k, (A + B * x i) ^ 2 := by
  have pn : (0:ℝ) < 2 ^ n := by positivity
  have vt : ∀ q : Fin 2 → ℕ, volume.real (ti n q) = ((2:ℝ) ^ n)⁻¹ ^ 2 := fun q => by
    have : ti n q = Set.univ.pi fun j => Set.Ico ((q j : ℝ) / 2 ^ n) (((q j : ℝ) + 1) / 2 ^ n) := by ext x; simp [ti, Set.mem_pi]
    rw [this, Measure.real, volume_pi_pi]
    have e : ∀ i, ((q i : ℝ) + 1) / 2 ^ n - (q i : ℝ) / 2 ^ n = (2 ^ n)⁻¹ := fun i => by field_simp; ring
    simp only [Real.volume_Ico, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have I : ∫ x in cell n k, (A + B * x i) ^ 2 = ((2:ℝ) ^ n)⁻¹ ^ 2 * ∫ t in (((k i : ℕ) : ℝ) / 2 ^ n)..((((k i : ℕ) : ℝ) + 1) / 2 ^ n), (A + B * t) ^ 2 := by
    rw [cell_oc, setIntegral_congr_set (oc_hc n _), fub (F := fun x => (A + B * x i) ^ 2) (by fun_prop) n _ i]
    simp only [Fin.insertNth_apply_same]
    rw [setIntegral_const, vt, smul_eq_mul]
  have J : ∫ t in (((k i : ℕ) : ℝ) / 2 ^ n)..((((k i : ℕ) : ℝ) + 1) / 2 ^ n), (A + B * t) ^ 2 =
      (A ^ 2 * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) + A * B * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) ^ 2 + B ^ 2 * ((((k i : ℕ) : ℝ) + 1) / 2 ^ n) ^ 3 / 3) -
      (A ^ 2 * (((k i : ℕ) : ℝ) / 2 ^ n) + A * B * (((k i : ℕ) : ℝ) / 2 ^ n) ^ 2 + B ^ 2 * (((k i : ℕ) : ℝ) / 2 ^ n) ^ 3 / 3) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => A ^ 2 * t + A * B * t ^ 2 + B ^ 2 * t ^ 3 / 3) (fun t _ => ?_) ((by fun_prop : Continuous fun t : ℝ => (A + B * t) ^ 2).intervalIntegrable _ _)
    have := (((hasDerivAt_id t).const_mul (A ^ 2)).add (((hasDerivAt_pow 2 t)).const_mul (A * B))).add (((hasDerivAt_pow 3 t).const_mul (B ^ 2)).div_const 3)
    refine this.congr_deriv ?_
    push_cast; ring
  rw [I, J]
  set s : ℝ := (2 ^ n)⁻¹ with hs
  have s0 : 0 < s := by positivity
  have e2 : (((k i : ℕ) : ℝ) + 1) / 2 ^ n = ((k i : ℕ) : ℝ) / 2 ^ n + s := by rw [hs]; ring
  rw [e2]
  set u : ℝ := ((k i : ℕ) : ℝ) / 2 ^ n
  have m : max |A + B * u| |A + B * (u + s)| ^ 2 ≤ 4 / 3 * ((A + B * u) ^ 2 + (A + B * u) * (A + B * (u + s)) + (A + B * (u + s)) ^ 2) := by
    rcases max_cases |A + B * u| |A + B * (u + s)| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h, sq_abs]
    · nlinarith [sq_nonneg ((A + B * u) + 2 * (A + B * (u + s)))]
    · nlinarith [sq_nonneg (2 * (A + B * u) + (A + B * (u + s)))]
  calc _ ≤ s ^ 3 * (4 / 3 * ((A + B * u) ^ 2 + (A + B * u) * (A + B * (u + s)) + (A + B * (u + s)) ^ 2)) := by gcongr
    _ = _ := by ring
theorem PL.item4 {n U} (h : PL n U) : Item4 U n := by
  obtain ⟨φ, h⟩ := h
  have pn : (0:ℝ) < 2 ^ n := by positivity
  let A : Cx n → Fin 3 → ℝ := fun k i => φ i (fun j => k j) - (φ i (up (fun j => k j) i) - φ i (fun j => k j)) * (k i : ℕ)
  let B : Cx n → Fin 3 → ℝ := fun k i => 2 ^ n * (φ i (up (fun j => k j) i) - φ i (fun j => k j))
  have hU : ∀ k i, ∀ x ∈ cell n k, U x i = A k i + B k i * x i := fun k i x hx => by rw [h k x hx]; unfold RT; rw [PW_in hx]
  refine ⟨A, B, hU, fun k k' i hj hi => ?_, fun G i => ?_⟩
  · have e : (fun j => (k' j : ℕ)) = up (fun j => (k j : ℕ)) i := by
      funext j; unfold up; rcases eq_or_ne j i with rfl | h
      · rw [Function.update_self]; exact hi
      · rw [Function.update_of_ne h, hj j h]
    have ec : ((k' i : ℕ) : ℝ) = (k i : ℕ) + 1 := by exact_mod_cast hi
    simp only [A, B]; rw [e, ec]; field_simp; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => (aff_sq n k i (A k i) (B k i)).trans (le_of_eq ?_)
    congr 1
    exact setIntegral_congr_fun (meas_oc n _) fun x hx => by simp only [hU k i x hx]

/-! ## one square: the two tangential components -/
section two
variable (R : ℕ → ℕ → ℝ)
def T0 (a b : ℕ) : ℝ := if a % 2 = 1 then -(R (a - 1) b - R a b) / 4 else 0
def T1 (a b : ℕ) : ℝ := if b % 2 = 1 then -(R (2 * (a / 2)) (b - 1) + R (2 * (a / 2) + 1) (b - 1)) / 4 else 0
variable {R} {N : ℕ} (hb : ∀ m < N, ∀ p < N, R (2 * m) (2 * p) + R (2 * m + 1) (2 * p) + R (2 * m) (2 * p + 1) + R (2 * m + 1) (2 * p + 1) = 0)
include hb
lemma T_div {a b : ℕ} (ha : a < 2 * N) (hb' : b < 2 * N) : T0 R (a + 1) b - T0 R a b + (T1 R a (b + 1) - T1 R a b) = -R a b / 2 := by
  have H := hb (a / 2) (by omega) (b / 2) (by omega)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' a <;> obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' b
  all_goals
    simp only [T0, T1]
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rw [show 2 * m / 2 = m by omega] at *
    simp only [Nat.add_sub_cancel]; linarith
  · rw [show 2 * m / 2 = m by omega, show (2 * p + 1) / 2 = p by omega] at H
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 * m / 2 = m by omega]
    simp only [Nat.add_sub_cancel]; linarith
  · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega), show (2 * m + 1) / 2 = m by omega]
    simp only [Nat.add_sub_cancel]; linarith
  · rw [show (2 * m + 1) / 2 = m by omega, show (2 * p + 1) / 2 = p by omega] at H
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), show (2 * m + 1) / 2 = m by omega]
    simp only [Nat.add_sub_cancel]; linarith
omit hb in
lemma sum_two (f : ℕ → ℝ) (N : ℕ) : ∑ a ∈ Finset.range (2 * N), f a = ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
lemma T_en : ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), (T0 R a b ^ 2 + T0 R (a + 1) b ^ 2 + (T1 R a b ^ 2 + T1 R a (b + 1) ^ 2)) ≤
    1 / 2 * ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), R a b ^ 2 := by
  rw [sum_two, sum_two, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [sum_two, sum_two, sum_two, sum_two, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have H := hb m (Finset.mem_range.1 hm) p (Finset.mem_range.1 hp)
  have a1 : ∀ b, T0 R (2 * m) b = 0 := fun b => if_neg (by omega)
  have a2 : ∀ b, T0 R (2 * m + 1) b = -(R (2 * m) b - R (2 * m + 1) b) / 4 := fun b => if_pos (by omega)
  have a3 : ∀ b, T0 R (2 * m + 1 + 1) b = 0 := fun b => if_neg (by omega)
  have a4 : ∀ a, T1 R a (2 * p) = 0 := fun a => if_neg (by omega)
  have a5 : ∀ a, T1 R a (2 * p + 1 + 1) = 0 := fun a => if_neg (by omega)
  have a6 : T1 R (2 * m) (2 * p + 1) = -(R (2 * m) (2 * p) + R (2 * m + 1) (2 * p)) / 4 := by unfold T1; rw [if_pos (by omega), show 2 * m / 2 = m by omega]; rfl
  have a7 : T1 R (2 * m + 1) (2 * p + 1) = -(R (2 * m) (2 * p) + R (2 * m + 1) (2 * p)) / 4 := by unfold T1; rw [if_pos (by omega), show (2 * m + 1) / 2 = m by omega]; rfl
  simp only [a1, a2, a3, a4, a5, a6, a7]
  have H' : R (2 * m + 1) (2 * p + 1) = -(R (2 * m) (2 * p) + R (2 * m + 1) (2 * p) + R (2 * m) (2 * p + 1)) := by linarith
  rw [H']
  nlinarith [sq_nonneg (R (2 * m) (2 * p) + R (2 * m + 1) (2 * p)), sq_nonneg (R (2 * m) (2 * p) - R (2 * m + 1) (2 * p)), sq_nonneg (R (2 * m) (2 * p) + R (2 * m + 1) (2 * p) + 2 * R (2 * m) (2 * p + 1)),
    sq_nonneg (R (2 * m) (2 * p)), sq_nonneg (R (2 * m + 1) (2 * p))]
end two

/-! ## face values of one layer -/
/-- normal profile: `1, 1/2, 0, 0, …` -/
def wP (d : ℕ) : ℝ := if d = 0 then 1 else if d = 1 then 1 / 2 else 0
def vP (d : ℕ) : ℝ := if d < 2 then 1 else 0
lemma wP_ge {d : ℕ} (h : 2 ≤ d) : wP d = 0 := by unfold wP; rw [if_neg (by omega), if_neg (by omega)]
lemma vP_ge {d : ℕ} (h : 2 ≤ d) : vP d = 0 := by unfold vP; rw [if_neg (by omega)]
/-- contribution of the face `F = (a,b)` -/
def cF (M : ℕ) (R : Face → ℕ → ℕ → ℝ) (F : Face) (i : Fin 3) (k : Fin 3 → ℕ) : ℝ :=
  Fin.insertNth (α := fun _ => ℝ) F.1 (sg F.2 * wP (if F.2 then M - k F.1 else k F.1) * R F (k (F.1.succAbove 0)) (k (F.1.succAbove 1)))
    (fun t => vP (if F.2 then M - 1 - k F.1 else k F.1) * (if t = 0 then T0 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) else T1 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)))) i
def pW (M : ℕ) (R : Face → ℕ → ℕ → ℝ) (i : Fin 3) (k : Fin 3 → ℕ) : ℝ := ∑ F : Face, cF M R F i k
lemma cF_lin (M) (R R' : Face → ℕ → ℕ → ℝ) (c : ℝ) (F i k) : cF M (fun F a b => c * R F a b + R' F a b) F i k = c * cF M R F i k + cF M R' F i k := by
  unfold cF
  rcases Fin.eq_self_or_eq_succAbove F.1 i with rfl | ⟨t, rfl⟩
  · simp only [Fin.insertNth_apply_same]; ring
  · simp only [Fin.insertNth_apply_succAbove, T0, T1]; split_ifs <;> ring
lemma pW_lin (M) (R R' : Face → ℕ → ℕ → ℝ) (c : ℝ) : pW M (fun F a b => c * R F a b + R' F a b) = fun i k => c * pW M R i k + pW M R' i k := by
  funext i k; unfold pW; simp only [cF_lin]; rw [Finset.sum_add_distrib, Finset.mul_sum]
lemma up_self (k : Fin 3 → ℕ) (i) : up k i i = k i + 1 := Function.update_self ..
lemma up_ne (k : Fin 3 → ℕ) {i j} (h : j ≠ i) : up k i j = k j := Function.update_of_ne h ..
lemma sA01 (a : Fin 3) : a.succAbove 0 ≠ a.succAbove 1 := fun h => by have := Fin.succAbove_right_injective h; exact absurd this (by decide)
/-- values of `cF` at the two ends of a cell, normal component -/
lemma cF_n (M R) (F : Face) (k) : cF M R F F.1 k = sg F.2 * wP (if F.2 then M - k F.1 else k F.1) * R F (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) := by unfold cF; rw [Fin.insertNth_apply_same]
lemma cF_0 (M R) (F : Face) (k) : cF M R F (F.1.succAbove 0) k = vP (if F.2 then M - 1 - k F.1 else k F.1) * T0 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) := by unfold cF; rw [Fin.insertNth_apply_succAbove, if_pos rfl]
lemma cF_1 (M R) (F : Face) (k) : cF M R F (F.1.succAbove 1) k = vP (if F.2 then M - 1 - k F.1 else k F.1) * T1 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) := by unfold cF; rw [Fin.insertNth_apply_succAbove, if_neg (show ¬(1 : Fin 2) = 0 by decide)]
lemma cF_nu (M R) (F : Face) (k) : cF M R F F.1 (up k F.1) = sg F.2 * wP (if F.2 then M - (k F.1 + 1) else k F.1 + 1) * R F (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) := by
  rw [cF_n, up_self, up_ne k (Fin.succAbove_ne _ _), up_ne k (Fin.succAbove_ne _ _)]
lemma cF_0u (M R) (F : Face) (k) : cF M R F (F.1.succAbove 0) (up k (F.1.succAbove 0)) = vP (if F.2 then M - 1 - k F.1 else k F.1) * T0 (R F) (k (F.1.succAbove 0) + 1) (k (F.1.succAbove 1)) := by
  rw [cF_0, up_self, up_ne k (sA01 _).symm, up_ne k (Fin.succAbove_ne _ _).symm]
lemma cF_1u (M R) (F : Face) (k) : cF M R F (F.1.succAbove 1) (up k (F.1.succAbove 1)) = vP (if F.2 then M - 1 - k F.1 else k F.1) * T1 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1) + 1) := by
  rw [cF_1, up_self, up_ne k (sA01 _), up_ne k (Fin.succAbove_ne _ _).symm]
section
variable {R : Face → ℕ → ℕ → ℝ} {N : ℕ} (hb : ∀ F, ∀ m < N, ∀ p < N, R F (2 * m) (2 * p) + R F (2 * m + 1) (2 * p) + R F (2 * m) (2 * p + 1) + R F (2 * m + 1) (2 * p + 1) = 0)
include hb
lemma pW_div {k : Fin 3 → ℕ} (hk : ∀ i, k i < 2 * N) : ∑ i, (pW (2 * N) R i (up k i) - pW (2 * N) R i k) = 0 := by
  unfold pW
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun F _ => ?_
  rw [Fin.sum_univ_succAbove _ F.1, Fin.sum_univ_two, cF_nu, cF_0u, cF_1u, cF_n, cF_0, cF_1]
  have T := T_div (hb F) (hk (F.1.succAbove 0)) (hk (F.1.succAbove 1))
  have w : sg F.2 * wP (if F.2 then 2 * N - (k F.1 + 1) else k F.1 + 1) - sg F.2 * wP (if F.2 then 2 * N - k F.1 else k F.1) = vP (if F.2 then 2 * N - 1 - k F.1 else k F.1) / 2 := by
    have h := hk F.1
    obtain ⟨a, b⟩ := F
    cases b
    · simp only [Bool.false_eq_true, if_false, sg]
      rcases Nat.lt_or_ge (k a) 2 with h2 | h2
      · interval_cases (k a) <;> norm_num [wP, vP]
      · simp only [wP, vP]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
    · simp only [if_true, sg]
      simp only at h
      obtain ⟨d, hd⟩ : ∃ d, 2 * N = k a + 1 + d := ⟨2 * N - (k a + 1), by omega⟩
      rw [hd, show k a + 1 + d - (k a + 1) = d by omega, show k a + 1 + d - k a = d + 1 by omega, show k a + 1 + d - 1 - k a = d by omega]
      rcases Nat.lt_or_ge d 2 with h2 | h2
      · interval_cases d <;> norm_num [wP, vP]
      · simp only [wP, vP]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  linear_combination (R F (k (F.1.succAbove 0)) (k (F.1.succAbove 1))) * w + vP (if F.2 then 2 * N - 1 - k F.1 else k F.1) * T
end
/-- boundary values -/
lemma pW_bd {R : Face → ℕ → ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (F : Face) (q : Fin 2 → ℕ) :
    sg F.2 * pW (2 * N) R F.1 (Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then 2 * N else 0) q) = R F (q 0) (q 1) := by
  unfold pW
  have ss : ∀ b : Bool, sg b * sg b = 1 := fun b => by cases b <;> norm_num [sg]
  rw [Finset.sum_eq_single F]
  · rw [cF_n]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have : wP (if F.2 then 2 * N - (if F.2 then 2 * N else 0) else (if F.2 then 2 * N else 0)) = 1 := by cases F.2 <;> simp [wP]
    rw [this, mul_one, ← mul_assoc, ss, one_mul]
  · intro G _ hG
    by_cases h : G.1 = F.1
    · have hb : G.2 ≠ F.2 := fun h' => hG (Prod.ext h h')
      rw [← h, cF_n]
      simp only [Fin.insertNth_apply_same]
      have : wP (if G.2 then 2 * N - (if F.2 then 2 * N else 0) else (if F.2 then 2 * N else 0)) = 0 := by
        revert hb; cases G.2 <;> cases F.2 <;> intro hb <;> simp_all [wP] <;> omega
      rw [this]; ring
    · obtain ⟨t, ht⟩ : ∃ t, F.1 = G.1.succAbove t := by
        rcases Fin.eq_self_or_eq_succAbove G.1 F.1 with h' | h'
        · exact absurd h'.symm h
        · exact h'
      have ev : (Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then 2 * N else 0) q) (G.1.succAbove t) % 2 = 0 := by
        rw [← ht, Fin.insertNth_apply_same]; split_ifs <;> omega
      generalize (Fin.insertNth (α := fun _ => ℕ) F.1 (if F.2 then 2 * N else 0) q) = K at ev ⊢
      rw [ht]
      fin_cases t
      · refine (cF_0 _ _ _ _).trans ?_
        have ev' : K (G.1.succAbove 0) % 2 = 0 := ev
        unfold T0; rw [if_neg (show ¬K (G.1.succAbove 0) % 2 = 1 by omega), mul_zero]
      · refine (cF_1 _ _ _ _).trans ?_
        have ev' : K (G.1.succAbove 1) % 2 = 0 := ev
        unfold T1; rw [if_neg (show ¬K (G.1.succAbove 1) % 2 = 1 by omega), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
/-- vanishing in depth `≥ 2` -/
lemma pW_deep {R : Face → ℕ → ℕ → ℝ} {M : ℕ} {k : Fin 3 → ℕ} (hk : ∀ i, 2 ≤ k i ∧ k i + 3 ≤ M) (i) : pW M R i k = 0 ∧ pW M R i (up k i) = 0 := by
  constructor <;> refine Finset.sum_eq_zero fun F _ => ?_
  · unfold cF
    have h := hk F.1
    have h1 : wP (if F.2 then M - k F.1 else k F.1) = 0 := wP_ge (by split_ifs <;> omega)
    have h2 : vP (if F.2 then M - 1 - k F.1 else k F.1) = 0 := vP_ge (by split_ifs <;> omega)
    rw [h1, h2]
    rcases Fin.eq_self_or_eq_succAbove F.1 i with rfl | ⟨t, rfl⟩
    · rw [Fin.insertNth_apply_same]; ring
    · rw [Fin.insertNth_apply_succAbove, zero_mul]
  · rcases Fin.eq_self_or_eq_succAbove F.1 i with rfl | ⟨t, rfl⟩
    · rw [cF_nu]
      have h := hk F.1
      have h1 : wP (if F.2 then M - (k F.1 + 1) else k F.1 + 1) = 0 := wP_ge (by split_ifs <;> omega)
      rw [h1]; ring
    · unfold cF
      rw [Fin.insertNth_apply_succAbove, up_ne k (Fin.succAbove_ne _ _).symm]
      have h := hk F.1
      have h2 : vP (if F.2 then M - 1 - k F.1 else k F.1) = 0 := vP_ge (by split_ifs <;> omega)
      rw [h2, zero_mul]
/-- double sums -/
lemma dsum (M : ℕ) (f : ℕ → ℕ → ℝ) : ∑ q : Fin 2 → Fin M, f (q 0) (q 1) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, f a b := by
  rw [← (finTwoArrowEquiv (Fin M)).symm.sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range M, f a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => f a b)]
  exact Finset.sum_congr rfl fun b _ => by simp [finTwoArrowEquiv]
lemma w_sum (N : ℕ) (hN : 1 ≤ N) (b : Bool) : ∑ c ∈ Finset.range (2 * N), (wP (if b then 2 * N - c else c) ^ 2 + wP (if b then 2 * N - (c + 1) else c + 1) ^ 2) = 3 / 2 := by
  have h : ∀ N, 1 ≤ N → ∑ c ∈ Finset.range (2 * N), (wP c ^ 2 + wP (c + 1) ^ 2) = 3 / 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num [Finset.sum_range_succ, wP]
    | succ N hN ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [wP]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  cases b
  · simpa using h N hN
  · rw [← Finset.sum_range_reflect, ← h N hN]
    refine Finset.sum_congr rfl fun c hc => ?_
    have := Finset.mem_range.1 hc
    simp only [if_true]
    rw [show 2 * N - (2 * N - 1 - c) = c + 1 by omega, show 2 * N - (2 * N - 1 - c + 1) = c by omega, add_comm]
lemma v_sum (N : ℕ) (hN : 1 ≤ N) (b : Bool) : ∑ c ∈ Finset.range (2 * N), vP (if b then 2 * N - 1 - c else c) = 2 := by
  have h : ∀ N, 1 ≤ N → ∑ c ∈ Finset.range (2 * N), vP c = 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      show ∑ c ∈ Finset.range 2, vP c = 2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [vP]
    | succ N hN ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [vP]; rw [if_neg (by omega), if_neg (by omega)]; ring
  cases b
  · simpa using h N hN
  · rw [← h N hN, ← Finset.sum_range_reflect (fun c => vP c)]
    simp
lemma vP_sq (d) : vP d ^ 2 = vP d := by unfold vP; split_ifs <;> norm_num
/-- the energy of one layer -/
lemma pW_en {R : Face → ℕ → ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hb : ∀ F, ∀ m < N, ∀ p < N, R F (2 * m) (2 * p) + R F (2 * m + 1) (2 * p) + R F (2 * m) (2 * p + 1) + R F (2 * m + 1) (2 * p + 1) = 0) :
    ∑ k : Fin 3 → Fin (2 * N), ∑ i, (pW (2 * N) R i (fun j => k j) ^ 2 + pW (2 * N) R i (up (fun j => k j) i) ^ 2) ≤ 15 * ∑ F : Face, ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), R F a b ^ 2 := by
  have cs6 : ∀ i k, pW (2 * N) R i k ^ 2 ≤ 6 * ∑ F, cF (2 * N) R F i k ^ 2 := fun i k => by
    have := sq_sum_card (Finset.univ : Finset Face) (fun F => cF (2 * N) R F i k)
    rw [show (Finset.univ : Finset Face).card = 6 from rfl] at this; exact_mod_cast this
  have key : ∀ F : Face, ∑ k : Fin 3 → Fin (2 * N), ∑ i, (cF (2 * N) R F i (fun j => k j) ^ 2 + cF (2 * N) R F i (up (fun j => k j) i) ^ 2) ≤ 5 / 2 * ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), R F a b ^ 2 := fun F => by
    have e : ∀ k : Fin 3 → Fin (2 * N), ∑ i, (cF (2 * N) R F i (fun j => k j) ^ 2 + cF (2 * N) R F i (up (fun j => k j) i) ^ 2) =
        (wP (if F.2 then 2 * N - (k F.1 : ℕ) else (k F.1 : ℕ)) ^ 2 + wP (if F.2 then 2 * N - ((k F.1 : ℕ) + 1) else (k F.1 : ℕ) + 1) ^ 2) * R F (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) ^ 2 +
        vP (if F.2 then 2 * N - 1 - (k F.1 : ℕ) else (k F.1 : ℕ)) * (T0 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) ^ 2 + T0 (R F) (k (F.1.succAbove 0) + 1) (k (F.1.succAbove 1)) ^ 2 +
          (T1 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1)) ^ 2 + T1 (R F) (k (F.1.succAbove 0)) (k (F.1.succAbove 1) + 1) ^ 2)) := fun k => by
      rw [Fin.sum_univ_succAbove _ F.1, Fin.sum_univ_two, cF_nu, cF_0u, cF_1u, cF_n, cF_0, cF_1]
      have ss : sg F.2 ^ 2 = 1 := by cases F.2 <;> norm_num [sg]
      simp only [mul_pow, ss, vP_sq]; ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← (Fin.insertNthEquiv (fun _ : Fin 3 => Fin (2 * N)) F.1).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have d1 := dsum (2 * N) fun a b => R F a b ^ 2
    have d2 := dsum (2 * N) fun a b => T0 (R F) a b ^ 2 + T0 (R F) (a + 1) b ^ 2 + (T1 (R F) a b ^ 2 + T1 (R F) a (b + 1) ^ 2)
    have en := T_en (hb F)
    have s1 := (Fin.sum_univ_eq_sum_range (fun c => wP (if F.2 then 2 * N - c else c) ^ 2 + wP (if F.2 then 2 * N - (c + 1) else c + 1) ^ 2) (2 * N)).trans (w_sum N hN F.2)
    have s2 := (Fin.sum_univ_eq_sum_range (fun c => vP (if F.2 then 2 * N - 1 - c else c)) (2 * N)).trans (v_sum N hN F.2)
    refine (le_of_eq ((Finset.sum_congr rfl fun c _ => (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])).trans ?_)).trans (?_ : 3 / 2 * (∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), R F a b ^ 2) +
      2 * (∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), (T0 (R F) a b ^ 2 + T0 (R F) (a + 1) b ^ 2 + (T1 (R F) a b ^ 2 + T1 (R F) a (b + 1) ^ 2))) ≤ _)
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, s1, s2, d1, d2]
    · linarith
  calc _ ≤ ∑ k : Fin 3 → Fin (2 * N), ∑ i, 6 * ∑ F, (cF (2 * N) R F i (fun j => k j) ^ 2 + cF (2 * N) R F i (up (fun j => k j) i) ^ 2) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_add_distrib, mul_add]; exact add_le_add (cs6 _ _) (cs6 _ _)
    _ = 6 * ∑ F, ∑ k : Fin 3 → Fin (2 * N), ∑ i, (cF (2 * N) R F i (fun j => k j) ^ 2 + cF (2 * N) R F i (up (fun j => k j) i) ^ 2) := by
        simp only [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun F _ => Finset.sum_comm
    _ ≤ 6 * ∑ F, 5 / 2 * ∑ a ∈ Finset.range (2 * N), ∑ b ∈ Finset.range (2 * N), R F a b ^ 2 := by gcongr with F _; exact key F
    _ = _ := by rw [← Finset.mul_sum]; ring
end FHE
#print axioms FHE.PL.item4
#print axioms FHE.pW_en
#print axioms FHE.pW_bd
#print axioms FHE.pW_div
