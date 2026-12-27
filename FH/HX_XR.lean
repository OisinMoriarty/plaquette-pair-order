/-
FH.HX_XR: the zero mode (H37) for an abstract system: `zero_mode`; port of FH.HX_TW.
-/
import FH.HX_XQ

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3)

lemma zm_num3 {N a d X C g E : ℝ} (hN : 2000 ≤ N) (ha : 0.02 ≤ a) (X0 : 0 ≤ X) (hC : 1 ≤ C) (g0 : 0 ≤ g)
    (h1 : N * (a * d)^2 ≤ 4000000 * C^2 * (1 + g) * E) (h2 : E ≤ (200 * X + 102 * (N⁻¹)^2) / N)
    (h3 : 0.005 * (X - 307^2 * (N^4)⁻¹) - 2 / N * X ≤ d) : N^2 * X ≤ 1e18 * C^2 * (1 + g) := by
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
    have e : N^2 * (0.005 * (X - 307^2 * (N^4)⁻¹) - 2 / N * X) = 0.005 * Y - 471.245 * (N^2)⁻¹ - 2 / N * Y := by rw [hY]; field_simp; ring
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
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
variable {β : ℝ}
lemma nq_le (q : HI.Site L) : opN (nq n q) ≤ 3 := by
  have N0 := Nn_pos (L := L)
  unfold nq; refine (opN_smul' _ _).trans ?_
  rw [nNi, inv_mul_le_iff₀ N0]
  refine (opN_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => (3:ℝ)) fun x _ => ?_).trans (le_of_eq ?_))
  · refine (opN_smul' _ _).trans ?_; rw [RCLike.norm_conj, chi_n1, one_mul]; exact nx_le x
  · rw [Finset.sum_const, nsmul_eq_mul, card_N]
set_option maxHeartbeats 2000000 in
/-- **(H37)** -/
theorem zero_mode {cE Cf : ℝ} (eb : EnB L n β cE) (hβ : Nn L ≤ β) (hN : 2000 ≤ Nn L) (hC : 1 ≤ Cf) {ν : ℝ} (F0 : FI L n β ν Cf Pm.dl (0 : HI.Site L))
    (ha : 0.02 ≤ (HI.gib β (Hs L n) (Pop (bs L n))).re) (hlo : (ex (rG β (Hs L n)) (gP L n lo)).re ≤ ((Nn L)^4)⁻¹)
    (hν : ν = (ex (rG β (Hs L n)) (nq n (0 : HI.Site L))).re) (ν1 : |ν| ≤ 3) :
    (Nn L)^2 * sn (rG β (Hs L n)) (nt n ν (0 : HI.Site L)) ^ 2 ≤ 1e18 * (Cf * (cE + 2))^2 * (1 + gp (rG β (Hs L n)) ν Pm.dl (0 : HI.Site L)) := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have aC := aP_re (L := L) (n := n) β
  set ρ := rG β (Hs L n) with hρ
  set a : ℝ := (HI.gib β (Hs L n) (Pop (bs L n))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  set B : Matrix n n ℂ := bq n (0 : HI.Site L) with hB
  have hn : nt n ν (0 : HI.Site L) = nq n (0 : HI.Site L) - (ν:ℂ) • (1 : Matrix n n ℂ) := by unfold nt; rw [if_pos rfl]
  have o1 : opN (1 : Matrix n n ℂ) ≤ 1 := opN_iso (by rw [conjTranspose_one, one_mul])
  have n2' : opN (nt n ν (0 : HI.Site L) : Matrix n n ℂ) ≤ 6 := by
    rw [hn, sub_eq_add_neg, ← neg_smul]; refine (opN_add _ _).trans ?_
    have a1 : opN (nq n (0 : HI.Site L)) ≤ 3 := nq_le (L := L) 0
    have a2 := (opN_smul' (-(ν:ℂ)) (1 : Matrix n n ℂ)).trans (mul_le_mul_of_nonneg_left o1 (norm_nonneg _))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at a2; linarith
  have nh : (nt n ν (0 : HI.Site L) : Matrix n n ℂ)ᴴ = nt n ν (0 : HI.Site L) := by rw [nts, neg_zero]
  set c : ℂ := ex ρ (Bᴴ * sy (nt n ν (0 : HI.Site L)) B) with hc
  have hcP : nt n ν (0 : HI.Site L) * Pop (bs L n) = Pop (bs L n) * nt n ν (0 : HI.Site L) := by
    have := chg0.mp (Pop_chg (L := L) (n := n)); rw [hn, nq0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have cim : c.im = 0 := by
    refine ex_real st.herm ?_
    unfold Herm sy; rw [mul_smul_comm, conjTranspose_smul, show (star (1/2:ℂ)) = 1/2 by rw [FH.HX.Pm.half_r, Complex.star_def, Complex.conj_ofReal]]; congr 1
    rw [mul_add, conjTranspose_add]; congr 1
    · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, nh, mul_assoc]
    · rw [← mul_assoc, conjTranspose_mul, nh, conjTranspose_mul, conjTranspose_conjTranspose]; exact hcP
  have cr : c = (c.re : ℂ) := Complex.ext rfl (by rw [cim, Complex.ofReal_im])
  have cn : |c.re| ≤ 6 := by
    refine (Complex.abs_re_le_norm _).trans ((FH.HX.Pm.ex_le st _).trans ?_)
    have b1 := opN_b (n := n) (0 : HI.Site L); have b2 := opN_bs (n := n) (0 : HI.Site L)
    have s : opN (sy (nt n ν (0 : HI.Site L)) B) ≤ 6 := by
      unfold sy; refine (opN_smul' _ _).trans ?_
      rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
      have k1 := mul3 n2' b1; have k2 := mul3 b1 n2'; have := opN_add (nt n ν (0 : HI.Site L) * B) (B * nt n ν (0 : HI.Site L)); linarith
    have := mul3 b2 s; linarith
  set t : ℝ := c.re / a - (2 * Nn L)⁻¹ with ht
  have t1 : |t| ≤ 301 := by
    have k1 : |c.re / a| ≤ 300 := by rw [abs_div, abs_of_pos a0, div_le_iff₀ a0]; linarith
    have k2 : |(2 * Nn L)⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
    exact (abs_sub _ _).trans (by linarith)
  set D : Matrix n n ℂ := nt n ν (0 : HI.Site L) - (t:ℂ) • 1 with hD
  have ht3 : |ν + t| ≤ 304 := (abs_add_le _ _).trans (by linarith)
  have hD' : D = nq n (0 : HI.Site L) - ((ν + t : ℝ):ℂ) • 1 := by rw [hD, hn]; push_cast; module
  have Dh : Dᴴ = D := by rw [hD, conjTranspose_sub, nh, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have Dn : opN D ≤ 307 := by
    rw [hD, sub_eq_add_neg, ← neg_smul]; refine (opN_add _ _).trans ?_
    have a2 := (opN_smul' (-(t:ℂ)) (1 : Matrix n n ℂ)).trans (mul_le_mul_of_nonneg_left o1 (norm_nonneg _))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at a2; linarith
  have Dc : Chg L 0 D := by rw [hD]; exact (nt_chg ν 0).sub (one_chg.smul _)
  have hA : Chg L 1 (Bᴴ * D) := by have := (bp_chg (n := n) (0 : HI.Site L)).star.mul Dc; simpa using this
  -- the contracted number
  have hT : Tn ρ ν Pm.dl (0 : HI.Site L) (Bᴴ * D) = (a:ℂ) * (sn ρ (Bᴴ * D) ^ 2 : ℝ) := by
    have e0 : Tn ρ ν Pm.dl (0 : HI.Site L) (Bᴴ * D) = aP L ρ * ex ρ ((Bᴴ * D)ᴴ * sy (nt n ν (0 : HI.Site L)) Bᴴ) - c * ex ρ ((Bᴴ * D)ᴴ * Bᴴ) := by
      unfold Tn Pm.dl; rw [Finset.sum_eq_single 0]
      · rw [if_pos rfl, add_zero, neg_zero]; push_cast; rw [one_mul]
      · intro q _ hq; rw [if_neg hq]; push_cast; rw [zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have e1 : sy (nt n ν (0 : HI.Site L)) Bᴴ = Bᴴ * D + (((c.re / a : ℝ)):ℂ) • Bᴴ := by
      have := D_bs (nt n ν (0 : HI.Site L)) ν hn
      unfold sy; rw [this, hD, ht, mul_sub, mul_smul_comm, mul_one]; push_cast; module
    have e2 : ex ρ ((Bᴴ * D)ᴴ * (Bᴴ * D)) = ((sn ρ (Bᴴ * D) ^ 2 : ℝ):ℂ) := by
      rw [sn_sq st]; have := gib_re (L := L) (β := β) (Bᴴ * D); rw [gib_rG, ← hρ] at this; rw [this, Complex.ofReal_re]
    rw [e0, e1, mul_add, ex_add', mul_smul_comm, ex_smul', e2, aC]
    have : (a:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
    have k : (a:ℂ) * ((c.re / a : ℝ):ℂ) = c := by rw [← Complex.ofReal_mul, mul_div_cancel₀ _ a0.ne', ← cr]
    linear_combination (ex ρ ((Bᴴ * D)ᴴ * Bᴴ)) * k
  have F := F0 _ hA
  rw [← hρ, hT, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg (sq_nonneg _)] at F
  have E1 := en_D eb hβ D _ hD' ht3
  have E2 := en_prod eb hβ (Bᴴ * D) (by have := eb.c1; positivity) E1
  rw [← hρ] at E2
  have X0 := sq_nonneg (sn ρ D)
  have dA : dG β (Hs L n) (Bᴴ * D) ≤ sn ρ D ^ 2 := by
    rw [dG_sn2]; exact pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_bs (L := L) 0))) 2
  have dA' : dG β (Hs L n) (Bᴴ * D)ᴴ ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by
    rw [dG_sn2, conjTranspose_mul, Dh, conjTranspose_conjTranspose, D_b D _ hD', ← hρ]
    have c1 : sn ρ (B * D) ≤ sn ρ D := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b (L := L) 0))
    have c2 : sn ρ (((Nn L)⁻¹ : ℂ) • B) ≤ (Nn L)⁻¹ := by
      rw [sn_smul st, nNi]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_b (L := L) 0))
    have c3 := pow_le_pow_left₀ (sn_nn _) ((sn_sub st (B * D) (((Nn L)⁻¹ : ℂ) • B)).trans (add_le_add c1 c2)) 2
    nlinarith [sq_nonneg (sn ρ D - (Nn L)⁻¹)]
  have k3 : 1 ≤ cE + 2 := by linarith [eb.c1]
  have E3 : EG β (two (Hs L n)) ((Bᴴ * D) ⊗ₖ bq n (0 : HI.Site L)) + (dG β (two (Hs L n)) ((Bᴴ * D) ⊗ₖ bq n (0 : HI.Site L)) + dG β (two (Hs L n)) ((Bᴴ * D) ⊗ₖ bq n (0 : HI.Site L))ᴴ) / β ≤ (cE + 2) * ((200 * sn ρ D ^ 2 + 102 * ((Nn L)⁻¹)^2) / Nn L) := by
    refine E2.trans ?_; rw [← add_div, mul_div_assoc', ← mul_add]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (sn ρ D), sq_nonneg ((Nn L)⁻¹)]) (by linarith)) N0.le
  have F' : Nn L * (a * sn ρ (Bᴴ * D) ^ 2)^2 ≤ 4000000 * (Cf * (cE + 2))^2 * (1 + gp ρ ν Pm.dl (0 : HI.Site L)) * ((200 * sn ρ D ^ 2 + 102 * ((Nn L)⁻¹)^2) / Nn L) := by
    have g0 := gp_nn ρ ν Pm.dl (0 : HI.Site L)
    have W0 : 0 ≤ (200 * sn ρ D ^ 2 + 102 * ((Nn L)⁻¹)^2) / Nn L := by positivity
    refine F.trans ((mul_le_mul_of_nonneg_left E3 (by positivity)).trans ?_)
    have : (cE + 2) ≤ (cE + 2)^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 4000000 * Cf^2 * (1 + gp ρ ν Pm.dl (0 : HI.Site L)) * ((200 * sn ρ D ^ 2 + 102 * ((Nn L)⁻¹)^2) / Nn L) by positivity)
    linarith
  have l1' := low_P (L := L) st D
  have l2' : sn ρ (gP L n lo * D) ^ 2 ≤ 307^2 * ((Nn L)^4)⁻¹ := by
    have cm : gP L n lo * D = D * gP L n lo := by
      have := chg0.mp (gP_chg (L := L) (n := n) lo); rw [hD', nq0, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
    have q : sn ρ (gP L n lo) ^ 2 = (ex ρ (gP L n lo)).re := by
      rw [sn_sq st]; congr 2; rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lo; split_ifs <;> simp
    rw [cm]; refine (pow_le_pow_left₀ (sn_nn _) (sn_mul st D _) 2).trans ?_
    rw [mul_pow, q]; exact mul_le_mul (pow_le_pow_left₀ (opN_nonneg _) Dn 2) hlo (by rw [← q]; positivity) (by norm_num)
  have fin := zm_num3 hN ha X0 (one_le_mul_of_one_le_of_one_le hC k3) (gp_nn ρ ν Pm.dl 0) F' le_rfl (d := sn ρ (Bᴴ * D) ^ 2) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) fin
  -- variance
  have : sn ρ D ^ 2 = sn ρ (nt n ν (0 : HI.Site L)) ^ 2 + t^2 := by
    rw [sn_sq st, sn_sq st, Dh, nh, hD]
    have e : (nt n ν (0 : HI.Site L) - (t:ℂ) • (1 : Matrix n n ℂ)) * (nt n ν (0 : HI.Site L) - (t:ℂ) • 1) = nt n ν (0 : HI.Site L) * nt n ν (0 : HI.Site L) - ((2 * t : ℝ):ℂ) • nt n ν (0 : HI.Site L) + ((t^2 : ℝ):ℂ) • 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; push_cast; module
    have m : (ex ρ (nt n ν (0 : HI.Site L))).re = 0 := by rw [hn, ex_sub', ex_smul', ex_one st, mul_one, Complex.sub_re, Complex.ofReal_re, ← hν, sub_self]
    rw [e, ex_add', ex_sub', ex_smul', ex_smul', ex_one st, mul_one, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, m, Complex.ofReal_re]; ring
  rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.zero_mode
