/-
FH.R8_D2Num. Adaptive cubic subdivision for the entire tilt interval.
Choose the first number of rows whose shorter side is in the small-tilt
window. Dividing by the row count leaves fewer than this many grid
units for the remainder, even when the tilt is just outside the window.
-/
import FH.R8_D2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR
variable {P : Params} {u n k : ℕ} {b : ℝ}

lemma rad_val (hp : ExpOk P) (hn : 0 < n) :
    DT.rad P n = (n : ℝ) ^ (-(P.γ + P.δ)) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < P.δ := div_pos hp.σpos (by norm_num)
  unfold DT.rad
  rw [← Real.rpow_add (by positivity), show -P.δ + -P.γ = -(P.γ + P.δ) by ring]
  exact min_eq_right (Real.rpow_le_rpow_of_exponent_le n1 (by linarith))

lemma rad_le_one (hp : ExpOk P) (hn : 0 < n) : DT.rad P n ≤ 1 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (min_le_left _ _).trans
    (Real.rpow_le_one_of_one_le_of_nonpos n1 (by linarith [hp.θpos, hp.θγ]))

lemma rad_lower (hp : ExpOk P) (hn : 0 < n) (hu : 0 < u)
    (he : u ≤ 4 * n) (hb : DT.rad P u ≤ b) :
    (n : ℝ) ^ (P.σ - 1) ≤ 4 * b ^ 2 := by
  have u1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ 4 * n := by exact_mod_cast he
  have h : P.σ - 1 ≤ -(P.γ + P.δ) * (↑(2 : ℕ) : ℝ) := by
    unfold Params.δ
    push_cast
    linarith [hp.s1, hp.σpos]
  rw [rad_val hp hu] at hb
  have he' : P.σ ≤ 1 := by linarith [hp.σpos, hp.s1, hp.θγ, hp.θpos]
  have a : (4 * (n : ℝ)) ^ (P.σ - 1) ≤ b ^ 2 := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) le (sub_nonpos.mpr he')).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le u1 h).trans ?_
    rw [Real.rpow_mul_natCast (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hb _
  rw [Real.mul_rpow (by norm_num) (by positivity)] at a
  have a1 : 1 / 4 ≤ (4 : ℝ) ^ (P.σ - 1) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hp.σpos])
  linarith only [a, mul_le_mul_of_nonneg_right a1 (show 0 ≤ (n : ℝ) ^ (P.σ - 1) by positivity)]

lemma prev_side (hk : 2 ≤ k) (hle : k ≤ n) : n / (k-1) ≤ 4 * (n / k) := by
  have k0 : 0 < k := by omega
  have w1 : 1 ≤ n / k := Nat.div_pos hle k0
  have e : n < (n / k + 1) * k := (Nat.div_lt_iff_lt_mul k0).1 (by omega)
  have d : (n / k + 1) * k ≤ (2 * (n / k)) * (2 * (k-1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [mul_mul_mul_comm, show (2 : ℕ) * 2 = 4 by decide, ← mul_assoc] at d
  exact ((Nat.div_lt_iff_lt_mul (show 0 < k - 1 by omega)).2 (e.trans_le d)).le

theorem grid_size (hp : ExpOk P) (hn : 1 ≤ n) (b : ℝ) :
    ∃ k w r : ℕ, n = k * w + r ∧ 1 ≤ k ∧ 1 ≤ w ∧ r < k ∧
      (w = 1 ∨ b ≤ DT.rad P (b₀ * w)) ∧
      ((b₀ : ℝ) * w) ^ (P.σ - 1) ≤ 4 * b ^ 2 + ((b₀ : ℝ) * n) ^ (P.σ - 1) := by
  classical
  let ok := fun k : ℕ => 1 ≤ k ∧ (k = n ∨ b ≤ DT.rad P (b₀ * (n / k)))
  have h : ∃ k, ok k := ⟨n, hn, Or.inl rfl⟩
  let k := Nat.find h
  have hk : 1 ≤ k := (Nat.find_spec h).1
  have hle : k ≤ n := Nat.find_min' h ⟨hn, Or.inl rfl⟩
  have hw : 1 ≤ n / k := Nat.div_pos hle hk
  refine ⟨k, n / k, n % k, (Nat.div_add_mod _ _).symm, hk, hw, Nat.mod_lt _ hk, ?_, ?_⟩
  · rcases (show ok k from Nat.find_spec h).2 with he | hb
    · exact Or.inl (by rw [he, Nat.div_self hn])
    · exact Or.inr hb
  · by_cases h1 : k = 1
    · rw [h1, Nat.div_one]
      exact le_add_of_nonneg_left (by positivity)
    have hk' : 2 ≤ k := by omega
    have hw' : 1 ≤ n / (k - 1) := Nat.div_pos (by omega) (by omega)
    have h' : ¬ok (k - 1) := Nat.find_min h (show k - 1 < k by omega)
    have hb : DT.rad P (b₀ * (n / (k - 1))) ≤ b :=
      le_of_not_ge (fun z => h' ⟨by omega, Or.inr z⟩)
    have a := rad_lower (n := b₀ * (n / k)) hp (by unfold b₀; positivity) (by unfold b₀; positivity)
      (by rw [mul_left_comm 4]; exact Nat.mul_le_mul_left _ (prev_side hk' hle)) hb
    push_cast at a
    exact a.trans (le_add_of_nonneg_right (by positivity))

end FH.R8
#print axioms FH.R8.grid_size
