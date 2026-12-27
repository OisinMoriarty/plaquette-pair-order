/-
FH.R8_QGeom. Rounded dyadic lengths and the lost-volume estimate.
-/
import FH.R8_QScale
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8.Q
open FH FH.DR FH.T.U
variable {D M L s n B U a t p : ℝ}

lemma side_down (h : 0 ≤ D) (j k : ℕ) :
    2 ^ k * FHGR.DN (j+k) D ≤ FHGR.DN j D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ (FHGR.DN_two h (j+k)).1).trans ih

lemma side_pair (j k : ℕ) : ∀ᶠ D : ℝ in atTop,
    512 ≤ side D (j+k) ∧ 2 ^ k * side D (j+k) ≤ side D j ∧
    side D j ≤ (2 ^ k + 1) * side D (j+k) := by
  filter_upwards [eventually_ge_atTop 0, (side_top (j+k)).eventually_ge_atTop
      (max 512 (256 * 2 ^ k))] with D hD hu
  change max 512 (256 * 2 ^ k) ≤ side D (j+k) at hu
  refine ⟨(le_max_left _ _).trans hu, ?_, ?_⟩
  · rw [← DN_eq, ← DN_eq]
    exact_mod_cast side_down hD j k
  · have hd := FHGR.DN_ge (R := D) (j+k)
    rw [DN_eq] at hd
    have he := FHGR.DN_le hD j
    rw [DN_eq] at he
    have eq : D / 2 ^ j = 2 ^ k * (D / 2 ^ (j+k)) := by rw [pow_add]; field_simp
    rw [eq] at he
    linarith only [he, (le_max_right _ _).trans hu,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)^k by positivity)]

lemma lost_vol (hn : 0 < n) (hs : 0 ≤ s) (hl : 0 ≤ L) (eq : L = (n-2) * s)
    (lo : n * s ≤ M) (hi : M ≤ (n+1) * s) :
    L ≤ M ∧ M^3 - L^3 ≤ (9 / n) * M^3 := by
  have hm : L ≤ M := by linarith
  have h0 := hl.trans hm
  have a : M-L ≤ 3 * s := by linarith
  have b : M^2 + M*L + L^2 ≤ 3 * M^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hm h0, pow_le_pow_left₀ hl hm 2]
  have c := mul_le_mul a b (by positivity) (by positivity)
  have d : M^3 - L^3 ≤ 9 * s * M^2 := by linarith only [c]
  refine ⟨hm, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith only [mul_le_mul_of_nonneg_right d hn.le, mul_le_mul_of_nonneg_right lo (sq_nonneg M)]

lemma frame_cost {C H : ℝ} (hh : 0 ≤ C) (hb : 0 ≤ B)
    (hn : 0 < n) (hs : 0 ≤ s) (hl : 0 ≤ L) (eq : L = (n-2) * s)
    (lo : n * s ≤ M) (hi : M ≤ (n+1) * s) :
    H * (9 * M^2) + ((p + a^2 * B) * M^3 + (a^2 * (U-B) * L^3 + C * L^2)) ≤
      (p + a^2 * (U + (B + |U|) * (9 / n))) * M^3 + (9 * H + C) * M^2 := by
  obtain ⟨hm, hd⟩ := lost_vol hn hs hl eq lo hi
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hm 2) hh
  have u : B-U ≤ B + |U| := by linarith [neg_le_abs U]
  have d := mul_le_mul u hd (sub_nonneg.2 (pow_le_pow_left₀ hl hm 3)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg a), c]

lemma frame_dims {u N M : ℕ} (hu : 512 ≤ b₀ * u) (hn : 3 ≤ N)
    (lo : N * (b₀ * u) ≤ M) :
    1 ≤ u ∧ 1 ≤ N-2 ∧ b₀ * u ≤ b₀ * ((N-2) * u) ∧
      2 * (b₀ * u) + b₀ * ((N-2) * u) ≤ M := by
  have p : 0 < u := Nat.pos_of_mul_pos_left (by omega : 0 < b₀ * u)
  have hN : 1 ≤ N-2 := by omega
  refine ⟨p, hN, Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hN), ?_⟩
  rw [mul_left_comm b₀, ← add_mul, show 2 + (N-2) = N by omega]
  exact lo

end FH.R8.Q
#print axioms FH.R8.Q.frame_cost
