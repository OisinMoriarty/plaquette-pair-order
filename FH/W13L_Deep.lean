/-
FH.W13L_Deep. The volume condition `Deep` at the stage N = J(L), for L large and a time side polynomial in L.
-/
import FH.W13L_Final
import FH.HY_Ar
open Filter
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.R6 FH.HI FH.C
open FHG (Fix3 Par Rj Jd)

theorem vol_form {L J : ℕ} [NeZero L] [NeZero J] : vol L J = 4 * (L:ℝ)^2 * J := by
  have e : (Fintype.card (Pl L) : ℝ) = (L:ℝ)^2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; push_cast; ring
  have v := vol_eq (d := L) (J := J)
  rw [e] at v; rw [v]; ring

/-- R_{J(L)}^ν beats every multiple of the logarithm of the volume (M ν > 4) -/
theorem deep_at [FHGR.U.Item3] {F : Fix3} (hF : F.Ok) {q : Par} (hR : 1 ≤ q.R₀) (V₀ C : ℝ) :
    ∃ L1 : ℕ, ∀ L : ℕ, L1 ≤ L → ∀ [NeZero L] (J : ℕ) [NeZero J], (J:ℝ) ≤ C * (L:ℝ)^6 →
      V₀ ≤ vol L J ∧ 60 * Real.log (vol L J) ≤ Rj F q (Jd F q L) ^ F.νt := by
  have hF' := hF
  obtain ⟨-, -, -, ⟨ν0, ρ1, ρν, Mν, -, -⟩, -⟩ := hF
  have t1 : Tendsto (fun L : ℕ => (L:ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have tl : Tendsto (fun L : ℕ => Real.log ((L:ℝ) + 2)) atTop atTop := Real.tendsto_log_atTop.comp t1
  let K : ℝ := 4 * |C| + 1
  have K1 : 1 ≤ K := by have := abs_nonneg C; simp only [K]; linarith
  have lK : 0 ≤ Real.log K := Real.log_nonneg K1
  have e1 : ∀ᶠ L : ℕ in atTop, 60 * (Real.log K + 8) + 1 ≤ Real.log ((L:ℝ) + 2) := tl.eventually_ge_atTop _
  have e2 : ∀ᶠ L : ℕ in atTop, max V₀ 1 ≤ (L:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨L1, h⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨L1, fun L hL _ J _ hJ => ?_⟩
  obtain ⟨h1, h2⟩ := h L hL
  have l1 : (1:ℝ) ≤ L := (le_max_right _ _).trans h2
  have lv : V₀ ≤ L := (le_max_left _ _).trans h2
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast NeZero.one_le
  rw [vol_form]
  have low : (L:ℝ) ≤ 4 * (L:ℝ)^2 * J := by nlinarith [mul_le_mul_of_nonneg_left j1 (by positivity : (0:ℝ) ≤ (L:ℝ)^2)]
  refine ⟨lv.trans low, ?_⟩
  set x := Real.log ((L:ℝ) + 2) with hx
  have x1 : 1 ≤ x := by linarith
  have up : 4 * (L:ℝ)^2 * J ≤ K * (L:ℝ)^8 := by
    have a : (J:ℝ) ≤ |C| * (L:ℝ)^6 := hJ.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    calc _ ≤ 4 * (L:ℝ)^2 * (|C| * (L:ℝ)^6) := by gcongr
      _ = 4 * |C| * (L:ℝ)^8 := by ring
      _ ≤ _ := by gcongr; simp only [K]; linarith
  have lg : Real.log (4 * (L:ℝ)^2 * J) ≤ Real.log K + 8 * x := by
    refine (Real.log_le_log (by positivity) up).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have : Real.log L ≤ x := Real.log_le_log (by linarith) (by linarith)
    push_cast; linarith
  have mem := FHGR.U.Rj_mem hF' (by linarith : 0 < q.R₀) (L:ℝ)
  rw [show Real.log (2 + (L:ℝ)) = x by rw [add_comm]] at mem
  have p : x ^ (4:ℕ) ≤ Rj F q (Jd F q L) ^ F.νt := by
    calc x ^ (4:ℕ) = x ^ (4:ℝ) := by norm_cast
      _ ≤ x ^ (F.M * F.νt) := Real.rpow_le_rpow_of_exponent_le x1 Mν.le
      _ = (x ^ F.M) ^ F.νt := Real.rpow_mul (by linarith) _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) mem.le ν0.le
  refine le_trans ?_ p
  have x2 : 60 * (Real.log K + 8) * x ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have x3 : x * x ≤ x ^ (4:ℕ) := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  nlinarith

/-- the time sides of the two ranges of β are polynomial in L -/
theorem side_le {t c Cβ : ℝ} (ht : 0 < t) {L J : ℕ} (hL : 1 ≤ L) (h : BLow L (t * J) ∨ BHigh c Cβ L (t * J)) :
    (J:ℝ) ≤ (2 + |Cβ|) / t * (L:ℝ)^6 := by
  have l1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have n : Nn L = (L:ℝ)^2 := by unfold Nn; ring
  have a := abs_nonneg Cβ
  have e : t * J ≤ (2 + |Cβ|) * (L:ℝ)^6 := by
    rcases h with h | h
    · refine h.2.trans ?_
      rw [n]
      have : (L:ℝ)^2 ≤ (L:ℝ)^6 := pow_le_pow_right₀ l1 (by norm_num)
      have : 0 ≤ (L:ℝ)^6 := by positivity
      nlinarith
    · refine h.2.trans ?_
      rw [n, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cβ]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
#print axioms deep_at
end FH.W13.L.Phys
