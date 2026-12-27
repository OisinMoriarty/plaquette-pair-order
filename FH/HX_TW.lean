/-
FH.HX_TW: the zero mode of Theorem H.16 for the pure model, (H37): `zero_mode`.
-/
import FH.HX_TV

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

lemma zm_num {N a d X C g E : ℝ} (hN : 2000 ≤ N) (ha : 0.02 ≤ a) (X0 : 0 ≤ X) (hC : 1 ≤ C) (g0 : 0 ≤ g)
    (h1 : N * (a * d)^2 ≤ 4000000 * C^2 * (1 + g) * E) (h2 : E ≤ (200 * X + 102 * (N⁻¹)^2) / N)
    (h3 : 0.005 * (X - 103^2 * (N^4)⁻¹) - 2 / N * X ≤ d) : N^2 * X ≤ 1e18 * C^2 * (1 + g) := by
  have N0 : 0 < N := by linarith
  have G1 : 1 ≤ C^2 * (1 + g) := by have : 1 ≤ C^2 := one_le_pow₀ hC; nlinarith
  obtain ⟨G, hG⟩ : ∃ G, G = C^2 * (1 + g) := ⟨_, rfl⟩
  rw [show 4000000 * C^2 * (1 + g) * E = 4000000 * (C^2 * (1 + g)) * E by ring] at h1; rw [mul_assoc]; rw [← hG] at h1 G1 ⊢
  by_cases y : N^2 * X ≤ 1000000
  · linarith
  push_neg at y
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N^2 * X := ⟨_, rfl⟩
  rw [← hY] at y ⊢
  have a1 : 0.003 * Y ≤ N^2 * d := by
    have k := mul_le_mul_of_nonneg_left h3 (sq_nonneg N)
    have e : N^2 * (0.005 * (X - 103^2 * (N^4)⁻¹) - 2 / N * X) = 0.005 * Y - 53.045 * (N^2)⁻¹ - 2 / N * Y := by rw [hY]; field_simp; ring
    rw [e] at k
    have i1 : (N^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have i2 : 2 / N ≤ 0.001 := by rw [div_le_iff₀ N0]; linarith
    have : 2 / N * Y ≤ 0.001 * Y := mul_le_mul_of_nonneg_right i2 (by linarith)
    linarith
  have a2 : N^3 * (N * (a * d)^2) ≤ 4000000 * G * (200 * Y + 102) := by
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))) (by positivity)).trans (le_of_eq ?_)
    rw [hY]; field_simp
  have a3 : N^3 * (N * (a * d)^2) = a^2 * (N^2 * d)^2 := by ring
  rw [a3] at a2
  have a4 : (0.02:ℝ)^2 * (0.003 * Y)^2 ≤ a^2 * (N^2 * d)^2 := mul_le_mul (pow_le_pow_left₀ (by norm_num) ha 2) (pow_le_pow_left₀ (by linarith) a1 2) (sq_nonneg _) (sq_nonneg _)
  have a5 : 4000000 * G * (200 * Y + 102) ≤ 4000000 * G * (201 * Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a6 : 3.6e-9 * Y * Y ≤ 8.04e8 * G * Y := by linarith
  have := le_of_mul_le_mul_right a6 (by linarith : 0 < Y); linarith

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
def dl (q : HI.Site L) : ℝ := if q = 0 then 1 else 0
set_option maxHeartbeats 2000000 in
/-- **(H37)** -/
theorem zero_mode (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) (hN : 2000 ≤ Nn L) {Cf : ℝ} (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (hC : 1 ≤ Cf)
    (h : ∀ j, (Nn L)⁻¹ * ∑ q : HI.Site L, ‖mk dl j q‖ ≤ Cf) (ha : 0.02 ≤ (HI.gib β (Hm L μ) (Pop (bS L))).re) (hlo : (ex (rG β (Hm L μ)) (gP L lo)).re ≤ ((Nn L)^4)⁻¹)
    {ν : ℝ} (hν : ν = (ex (rG β (Hm L μ)) (nq 0)).re) (ν0 : 0 ≤ ν) (ν1 : ν ≤ 1) :
    (Nn L)^2 * sn (rG β (Hm L μ)) (nt ν 0) ^ 2 ≤ 1e18 * Cf^2 * (1 + gp (rG β (Hm L μ)) ν dl 0) := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  have aC := aP_re (L := L) β μ
  set ρ := rG β (Hm L μ) with hρ
  set a : ℝ := (HI.gib β (Hm L μ) (Pop (bS L))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  set B : SOp L := bq 0 with hB
  have hn : nt ν 0 = nq 0 - (ν:ℂ) • (1 : SOp L) := by unfold nt; rw [if_pos rfl]
  have o1 : opN (1 : SOp L) ≤ 1 := opN_iso (by rw [conjTranspose_one, one_mul])
  have n2' : opN (nt ν 0 : SOp L) ≤ 2 := by
    rw [hn, sub_eq_add_neg, ← neg_smul]; refine (opN_add _ _).trans ?_
    have a1 := instP.le _ (nq_NP (0 : HI.Site L))
    have a2 := (opN_smul' (-(ν:ℂ)) (1 : SOp L)).trans (mul_le_mul_of_nonneg_left o1 (norm_nonneg _))
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ν0] at a2; linarith
  have nh : (nt ν 0 : SOp L)ᴴ = nt ν 0 := by rw [nts, neg_zero]
  set c : ℂ := ex ρ (Bᴴ * sy (nt ν 0) B) with hc
  have hcP : nt ν 0 * Pop (bS L) = Pop (bS L) * nt ν 0 := by
    have := chg0.mp (Pop_chg (L := L)); rw [hn, nq0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have cim : c.im = 0 := by
    refine ex_real st.herm ?_
    unfold Herm sy; rw [mul_smul_comm, conjTranspose_smul, show (star (1/2:ℂ)) = 1/2 by rw [half_r, Complex.star_def, Complex.conj_ofReal]]; congr 1
    rw [mul_add, conjTranspose_add]; congr 1
    · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, nh, mul_assoc]
    · rw [← mul_assoc, conjTranspose_mul, nh, conjTranspose_mul, conjTranspose_conjTranspose]; exact hcP
  have cr : c = (c.re : ℂ) := Complex.ext rfl (by rw [cim, Complex.ofReal_im])
  have cn : |c.re| ≤ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((ex_le st _).trans ?_)
    have b1 := opN_b (0 : HI.Site L); have b2 := opN_bs (0 : HI.Site L)
    have s : opN (sy (nt ν 0) B) ≤ 2 := by
      unfold sy; refine (opN_smul' _ _).trans ?_
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      have k1 := mul3 n2' b1; have k2 := mul3 b1 n2'; have := opN_add (nt ν 0 * B) (B * nt ν 0); linarith
    have := mul3 b2 s; linarith
  set t : ℝ := c.re / a - (2 * Nn L)⁻¹ with ht
  have t1 : |t| ≤ 101 := by
    have k1 : |c.re / a| ≤ 100 := by rw [abs_div, abs_of_pos a0, div_le_iff₀ a0]; linarith
    have k2 : |(2 * Nn L)⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
    exact (abs_sub _ _).trans (by linarith)
  set D : SOp L := nt ν 0 - (t:ℂ) • 1 with hD
  have hD' : D = nq 0 - ((ν + t : ℝ):ℂ) • 1 := by rw [hD, hn]; push_cast; module
  have Dh : Dᴴ = D := by rw [hD, conjTranspose_sub, nh, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have Dn : opN D ≤ 103 := by
    rw [hD, sub_eq_add_neg, ← neg_smul]; refine (opN_add _ _).trans ?_
    have a2 := (opN_smul' (-(t:ℂ)) (1 : SOp L)).trans (mul_le_mul_of_nonneg_left o1 (norm_nonneg _))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at a2; linarith
  have Dc : Chg 0 D := by rw [hD]; exact (nt_chg ν 0).sub (one_chg.smul _)
  have hA : Chg 1 (Bᴴ * D) := by have := (bp_chg (0 : HI.Site L)).star.mul Dc; simpa using this
  -- the contracted number
  have hT : Tn ρ ν dl 0 (Bᴴ * D) = (a:ℂ) * (sn ρ (Bᴴ * D) ^ 2 : ℝ) := by
    have e0 : Tn ρ ν dl 0 (Bᴴ * D) = aP ρ * ex ρ ((Bᴴ * D)ᴴ * sy (nt ν 0) Bᴴ) - c * ex ρ ((Bᴴ * D)ᴴ * Bᴴ) := by
      unfold Tn dl; rw [Finset.sum_eq_single 0]
      · rw [if_pos rfl, add_zero, neg_zero]; push_cast; rw [one_mul]
      · intro q _ hq; rw [if_neg hq]; push_cast; rw [zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e1 : sy (nt ν 0) Bᴴ = Bᴴ * D + (((c.re / a : ℝ)):ℂ) • Bᴴ := by
      have := D_bs (nt ν 0) ν hn
      unfold sy; rw [this, hD, ht, mul_sub, mul_smul_comm, mul_one]; push_cast; module
    have e2 : ex ρ ((Bᴴ * D)ᴴ * (Bᴴ * D)) = ((sn ρ (Bᴴ * D) ^ 2 : ℝ):ℂ) := by
      rw [sn_sq st]; have := gib_re (β := β) (μ := μ) (Bᴴ * D); rw [gib_rG, ← hρ] at this; rw [this, Complex.ofReal_re]
    rw [e0, e1, mul_add, ex_add', mul_smul_comm, ex_smul', e2, aC]
    have : (a:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
    have k : (a:ℂ) * ((c.re / a : ℝ):ℂ) = c := by rw [← Complex.ofReal_mul, mul_div_cancel₀ _ a0.ne', ← cr]
    linear_combination (ex ρ ((Bᴴ * D)ᴴ * Bᴴ)) * k
  have F := field_ineq (ν := ν) β0 (lm := dl) (by unfold dl; rw [if_pos rfl]) hk hC h ha 0 hA
  rw [← hρ, hT, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg (sq_nonneg _)] at F
  have E1 := en_D hμ hβ D _ hD'
  have E2 := en_prod hμ hβ (Bᴴ * D) (by positivity) E1
  rw [← hρ] at E2
  have X0 := sq_nonneg (sn ρ D)
  have dA : dG β (Hm L μ) (Bᴴ * D) ≤ sn ρ D ^ 2 := by
    rw [dG_sn2]; exact pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_bs 0))) 2
  have dA' : dG β (Hm L μ) (Bᴴ * D)ᴴ ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by
    rw [dG_sn2, conjTranspose_mul, Dh, conjTranspose_conjTranspose, D_b D _ hD', ← hρ]
    have c1 : sn ρ (B * D) ≤ sn ρ D := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b 0))
    have c2 : sn ρ (((Nn L)⁻¹ : ℂ) • B) ≤ (Nn L)⁻¹ := by
      rw [sn_smul st, nNi]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_b 0))
    have c3 := pow_le_pow_left₀ (sn_nn _) ((sn_sub st (B * D) (((Nn L)⁻¹ : ℂ) • B)).trans (add_le_add c1 c2)) 2
    nlinarith [sq_nonneg (sn ρ D - (Nn L)⁻¹)]
  have E3 : EG β (two (Hm L μ)) ((Bᴴ * D) ⊗ₖ bq 0) + (dG β (two (Hm L μ)) ((Bᴴ * D) ⊗ₖ bq 0) + dG β (two (Hm L μ)) ((Bᴴ * D) ⊗ₖ bq 0)ᴴ) / β ≤ (200 * sn ρ D ^ 2 + 102 * ((Nn L)⁻¹)^2) / Nn L := by
    refine E2.trans ?_; rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) N0.le
  have l1' := low_P st D
  have l2' : sn ρ (gP L lo * D) ^ 2 ≤ 103^2 * ((Nn L)^4)⁻¹ := by
    have cm : gP L lo * D = D * gP L lo := by
      have := chg0.mp (gP_chg (L := L) lo); rw [hD', nq0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
    have q : sn ρ (gP L lo) ^ 2 = (ex ρ (gP L lo)).re := by
      rw [sn_sq st]; congr 2; rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lo; split_ifs <;> simp
    rw [cm]; refine (pow_le_pow_left₀ (sn_nn _) (sn_mul st D _) 2).trans ?_
    rw [mul_pow, q]; exact mul_le_mul (pow_le_pow_left₀ (opN_nonneg _) Dn 2) hlo (by rw [← q]; positivity) (by norm_num)
  have fin := zm_num hN ha X0 hC (gp_nn ρ ν dl 0) F E3 (d := sn ρ (Bᴴ * D) ^ 2) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) fin
  -- variance
  have : sn ρ D ^ 2 = sn ρ (nt ν 0) ^ 2 + t^2 := by
    rw [sn_sq st, sn_sq st, Dh, nh, hD]
    have e : (nt ν 0 - (t:ℂ) • (1 : SOp L)) * (nt ν 0 - (t:ℂ) • 1) = nt ν 0 * nt ν 0 - ((2 * t : ℝ):ℂ) • nt ν 0 + ((t^2 : ℝ):ℂ) • 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; push_cast; module
    have m : (ex ρ (nt ν 0)).re = 0 := by rw [hn, ex_sub', ex_smul', ex_one st, mul_one, Complex.sub_re, Complex.ofReal_re, ← hν, sub_self]
    rw [e, ex_add', ex_sub', ex_smul', ex_smul', ex_one st, mul_one, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, m, Complex.ofReal_re]; ring
  rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.zero_mode
