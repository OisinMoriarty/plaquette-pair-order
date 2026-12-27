/-
FH.HX_TK: (H28) in the form used by the wedge: a pair of filters with `p' ≤ N^{1/8} p` gives `Wd`.
-/
import FH.HX_TJ

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

set_option maxHeartbeats 1000000 in
/-- arithmetic of (H28) -/
lemma h28_num {c κ m M p p' a1 a2 s' J E1 E2 : ℝ} (hc : 1 ≤ c) (k0 : 0 < κ) (k1 : κ ≤ 1) (hp : κ^4 ≤ p) (hpp : p' ≤ M * p) (hs : s'^2 = p') (s0 : 0 ≤ s') (kM : κ * M = m^7) (m1 : m^7 ≤ 1) (m0 : 0 ≤ m)
    (a10 : 0 ≤ a1) (a20 : 0 ≤ a2) (hJ : a1^2 + a2^2 = J * p') (J0 : 0 ≤ J) (J2 : J ≤ 2)
    (h1 : E1 + E2 ≤ c * κ * p + 5/2 * c^2 * κ * ((a1 + a2) * s') + 2 * c^2 * κ^2 * p' + 4 * (c * κ^5))
    (h2 : -((a2 + c * κ^5)^2 * κ) ≤ E2) : E1 ≤ p * (2 * (7 * c^2 + 8) * κ + (7 * c^2 + 8) * m^7 * Real.sqrt J) := by
  set r := Real.sqrt J with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r^2 = J := Real.sq_sqrt J0
  have p'0 : 0 ≤ p' := by rw [← hs]; positivity
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have rl : r ≤ 3/2 := by nlinarith
  have t1 : (a1 + a2) * s' ≤ 3/2 * (r * p') := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (a1 + a2)^2 ≤ 2 * (J * p') := by nlinarith [sq_nonneg (a1 - a2)]
    calc ((a1 + a2) * s')^2 = (a1 + a2)^2 * p' := by rw [mul_pow, hs]
      _ ≤ 2 * (J * p') * p' := mul_le_mul_of_nonneg_right this p'0
      _ ≤ (9/4) * (r^2 * p'^2) := by rw [r2]; have : 0 ≤ J * p' * p' := by positivity
                                     nlinarith
      _ = _ := by ring
  have t2 : a2^2 ≤ 3/2 * (r * p') := by
    have : J ≤ 3/2 * r := by rw [← r2]; nlinarith
    have := mul_le_mul_of_nonneg_right this p'0
    nlinarith [sq_nonneg a1]
  have t3 : (a2 + c * κ^5)^2 ≤ 3 * (r * p') + 2 * (c^2 * κ^5) := by
    have : (c * κ^5)^2 ≤ c^2 * κ^5 := by
      rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (κ^5)^2 = κ^5 * κ^5 := by ring
        _ ≤ κ^5 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ k0.le k1) (by positivity)
        _ = _ := by ring
    have h0 := sq_nonneg (a2 - c * κ^5)
    have h1 : (a2 + c * κ^5)^2 + (a2 - c * κ^5)^2 = 2 * a2^2 + 2 * (c * κ^5)^2 := by ring
    linarith
  have q1 : κ * (r * p') ≤ m^7 * r * p := by
    calc κ * (r * p') ≤ κ * (r * (M * p)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp r0) k0.le
      _ = κ * M * r * p := by ring
      _ = _ := by rw [kM]
  have q2 : κ^2 * p' ≤ κ * p := by
    calc κ^2 * p' ≤ κ^2 * (M * p) := mul_le_mul_of_nonneg_left hpp (by positivity)
      _ = κ * M * (κ * p) := by ring
      _ ≤ 1 * (κ * p) := by rw [kM]; exact mul_le_mul_of_nonneg_right m1 (by positivity)
      _ = _ := one_mul _
  have q3 : κ^5 ≤ κ * p := by
    calc κ^5 = κ * κ^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp k0.le
  have cc : c ≤ c^2 := by nlinarith
  have u1 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 5/2 * c^2 * κ by positivity)
  have u2 := mul_le_mul_of_nonneg_left t3 k0.le
  have u3 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ 15/4 * c^2 + 3 by positivity)
  have u4 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ 2 * c^2 by positivity)
  have u5 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ 4 * c by linarith)
  have u6 : κ * (2 * (c^2 * κ^5)) ≤ 2 * c^2 * (κ * p) := by
    calc _ = 2 * c^2 * (κ * κ^5) := by ring
      _ ≤ 2 * c^2 * (1 * κ^5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 (by positivity)) (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left q3 (by positivity)
  have u7 := mul_le_mul_of_nonneg_right cc (show 0 ≤ κ * p by positivity)
  have tot : E1 ≤ (4 * c^2 + 5 * c^2) * (κ * p) + (15/4 * c^2 + 3) * (m^7 * r * p) := by linarith
  refine tot.trans ?_
  have v1 : (4 * c^2 + 5 * c^2) * (κ * p) ≤ 2 * (7 * c^2 + 8) * (κ * p) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have v2 : (15/4 * c^2 + 3) * (m^7 * r * p) ≤ (7 * c^2 + 8) * (m^7 * r * p) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith

/-- (H1) for the pure model with constant `Cz` -/
def Hz (L : ℕ) [NeZero L] (β μ M Cz : ℝ) : Prop := ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hm L μ) - (h:ℂ) • Jj (bS L) j) ≤ Real.exp (β * (Cz * (M⁻¹)^4)) * pf β (two (Hm L μ))

section W
variable {L : ℕ} [NeZero L] {β μ : ℝ}
lemma dG_sn (hβ : 0 < β) (X : SOp L) : dG β (Hm L μ) X = sn (rG β (Hm L μ)) X ^ 2 := by rw [sn_sq (rG_state (Hm_h μ) β)]; unfold dG; rw [gib_rG]
lemma EG_ex (X : SOp L) : EG β (Hm L μ) X = (ex (rG β (Hm L μ)) (Xᴴ * brk (Hm L μ) X)).re := by unfold EG; rw [gib_rG]; rfl
lemma EG_low (hβ : 0 < β) (hN : Nn L ≤ β) (X : SOp L) {b : ℝ} (hb : sn (rG β (Hm L μ)) Xᴴ ≤ b) : -(b^2 * (Nn L)⁻¹) ≤ EG β (Hm L μ) X := by
  have h := (H_2_2_proof _ (Hm L μ) X β (Hm_h μ) hβ).1
  refine le_trans (neg_le_neg ?_) h
  rw [dG_sn hβ, div_eq_mul_inv]
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine mul_le_mul (pow_le_pow_left₀ (sn_nn _) hb 2) (inv_anti₀ Nn_pos (hN.trans ?_)) (by positivity) (sq_nonneg _)
  exact le_mul_of_one_le_left hβ.le e1
set_option maxHeartbeats 1000000 in
theorem wdOf {φ φ' : ℝ → ℝ} {c Cz M : ℝ} (hc : 1 ≤ c) (hz0 : 0 ≤ Cz) (hL : 4 ≤ L) (hβ : Nn L ≤ β) (hM : 0 < M) (hML : M^4 = L) (hz : Hz L β μ M Cz)
    (K : Cut c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ')) (Le : ∀ q, Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ') (bp (bS L) q) ∧ Let c (Nn L)⁻¹ (c * (Nn L)⁻¹^5) (Hm L μ) (gP L φ) (gP L φ') (bp (bS L) q)ᴴ)
    (hp : ((Nn L)⁻¹)^4 ≤ dG β (Hm L μ) (gP L φ)) (hpp : dG β (Hm L μ) (gP L φ') ≤ M * dG β (Hm L μ) (gP L φ)) :
    ∃ J, Wd (7 * c^2 + 8 + Cz) β μ M (gP L φ) J := by
  have hN := Nn_pos (L := L)
  have β0 : 0 < β := hN.trans_le hβ
  have hNM : Nn L = M^8 := by unfold Nn; rw [← hML]; ring
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have M1 : 1 ≤ M := by
    by_contra h; push_neg at h
    have : M^4 < 1 := pow_lt_one₀ hM.le h (by norm_num)
    linarith
  set m := M⁻¹ with hm
  have m0 : 0 < m := inv_pos.mpr hM
  have m1 : m ≤ 1 := inv_le_one_of_one_le₀ M1
  have mM : m * M = 1 := inv_mul_cancel₀ hM.ne'
  have κm : (Nn L)⁻¹ = m^8 := by rw [hNM, hm, inv_pow]
  have st := rG_state (Hm_h (L := L) μ) β
  set ρ := rG β (Hm L μ) with hρ
  set g := gP L φ
  set g' := gP L φ'
  rw [dG_sn β0, ← hρ] at hp hpp; rw [dG_sn β0, ← hρ] at hpp
  set κ := (Nn L)⁻¹
  have k0 : 0 < κ := inv_pos.mpr hN
  have k1 : κ ≤ 1 := by rw [κm]; exact pow_le_one₀ m0.le m1
  have kM : κ * M = m^7 := by rw [κm]; calc _ = m^7 * (m * M) := by ring
                                      _ = _ := by rw [mM, mul_one]
  have p0 : 0 < sn ρ g ^ 2 := lt_of_lt_of_le (by positivity) hp
  have p'0 : 0 < sn ρ g' ^ 2 := by
    have : 0 < sn ρ g := by have := sn_nn (ρ := ρ) g; by_contra h; have : sn ρ g = 0 := by linarith
                            rw [this] at p0; simp at p0
    have h2 : sn ρ g ≤ sn ρ g' := by
      calc sn ρ g = sn ρ (g * g') := by rw [K.gg]
        _ ≤ _ := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) K.g1)
    exact pow_pos (this.trans_le h2) 2
  obtain ⟨J, hJd⟩ : ∃ J : Site L → ℝ, ∀ q, J q = (sn ρ (bp (bS L) q * g')^2 + sn ρ ((bp (bS L) q)ᴴ * g')^2) / sn ρ g' ^ 2 := ⟨_, fun _ => rfl⟩
  have J0 : ∀ q, 0 ≤ J q := fun q => by rw [hJd]; exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) p'0.le
  have Js : ∑ q, J q ≤ 2 := by rw [Finset.sum_congr rfl fun q _ => hJd q, ← Finset.sum_div, div_le_iff₀ p'0]; exact pars_sn st g'
  have J2 : ∀ q, J q ≤ 2 := fun q => (Finset.single_le_sum (fun q _ => J0 q) (Finset.mem_univ q)).trans Js
  have JJ : ∀ q, sn ρ (bp (bS L) q * g')^2 + sn ρ ((bp (bS L) q)ᴴ * g')^2 = J q * sn ρ g' ^ 2 := fun q => by rw [hJd, div_mul_cancel₀ _ p'0.ne']
  have C0e : 7 * c^2 + 8 ≤ 7 * c^2 + 8 + Cz := by linarith
  have up : ∀ q, sn ρ g ^ 2 * (2 * (7 * c^2 + 8) * κ + (7 * c^2 + 8) * m^7 * Real.sqrt (J q)) ≤ dG β (Hm L μ) g * (2 * (7 * c^2 + 8 + Cz) * m^8 + (7 * c^2 + 8 + Cz) * m^7 * Real.sqrt (J q)) := fun q => by
    rw [dG_sn β0, κm]
    have r0 := Real.sqrt_nonneg (J q)
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) p0.le
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C0e (by positivity)) r0
  refine ⟨J, ⟨by nlinarith, hL, hM, hML, hβ, K.g1, gP_chg _, gP_mom _, by rw [dG_sn β0]; exact hp, ?_, J0, Js, fun q => ?_, fun q => ?_, fun j h hh => ?_⟩⟩
  · -- energy of the filter
    have h2 := congrArg Complex.re (H_2_2_proof _ (Hm L μ) g β (Hm_h μ) β0).2
    rw [Complex.ofReal_re, K.gh, gib_rG] at h2
    have h3 := cut_E st (Hm_h μ) K
    have h4 : EG β (Hm L μ) g ≤ 1/2 * (c * κ * sn ρ g' ^ 2 + 2 * (c * κ^5)) := by linarith
    rw [dG_sn β0]
    refine h4.trans ?_
    have a1 : κ * sn ρ g' ^ 2 ≤ m^7 * sn ρ g ^ 2 := by
      calc _ ≤ κ * (M * sn ρ g ^ 2) := mul_le_mul_of_nonneg_left hpp k0.le
        _ = κ * M * sn ρ g ^ 2 := by ring
        _ = _ := by rw [kM]
    have a2 : κ^5 ≤ m^7 * sn ρ g ^ 2 := by
      calc κ^5 = κ * κ^4 := by ring
        _ ≤ m^7 * sn ρ g ^ 2 := mul_le_mul (by rw [κm]; exact pow_le_pow_of_le_one m0.le m1 (by norm_num)) hp (by positivity) (by positivity)
    have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ c by linarith)
    have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ c by linarith)
    have b3 : 2 * c * (m^7 * sn ρ g ^ 2) ≤ (7 * c^2 + 8 + Cz) * (m^7 * sn ρ g ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have : 0 ≤ c * (m^7 * sn ρ g ^ 2) := by positivity
    linarith
  · refine le_trans ?_ (up q)
    have h1 := letter_E st (Hm_h μ) K (Le q).1 (Le q).2
    have lw := low_sn (A := (bp (bS L) q)ᴴ) st K (by rw [conjTranspose_conjTranspose]; exact (Le q).1)
    rw [conjTranspose_conjTranspose] at lw
    have h2 := EG_low β0 hβ ((bp (bS L) q)ᴴ * g) lw
    rw [← EG_ex, ← EG_ex] at h1
    refine h28_num (a1 := sn ρ ((bp (bS L) q)ᴴ * g')) (a2 := sn ρ (bp (bS L) q * g')) (M := M) (s' := sn ρ g') hc k0 k1 hp hpp rfl (sn_nn _) kM (pow_le_one₀ m0.le m1) m0.le (sn_nn _) (sn_nn _) (by rw [← JJ q]; ring) (J0 q) (J2 q) ?_ h2
    rw [add_comm (sn ρ ((bp (bS L) q)ᴴ * g'))]; exact h1
  · refine le_trans ?_ (up q)
    have h1 := letter_E st (Hm_h μ) K (Le q).1 (Le q).2
    have lw := low_sn (A := bp (bS L) q) st K (Le q).2
    have h2 := EG_low β0 hβ (bp (bS L) q * g) lw
    rw [← EG_ex, ← EG_ex, add_comm (EG β (Hm L μ) (bp (bS L) q * g))] at h1
    exact h28_num (a1 := sn ρ (bp (bS L) q * g')) (a2 := sn ρ ((bp (bS L) q)ᴴ * g')) (M := M) (s' := sn ρ g') hc k0 k1 hp hpp rfl (sn_nn _) kM (pow_le_one₀ m0.le m1) m0.le (sn_nn _) (sn_nn _) (JJ q) (J0 q) (J2 q) h1 h2
  · refine (hz j h hh).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) β0.le)) (pf_pos (two_he (Hm_h μ)) β).le)
    nlinarith
end W
end FH.HX.Pm
#print axioms FH.HX.Pm.wdOf
