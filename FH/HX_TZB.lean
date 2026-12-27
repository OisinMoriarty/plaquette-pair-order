/-
FH.HX_TZB: for Theorem H.16 of the pure model: the remainder over a shell ((H38)), the sums `Sp`, the passage from `A_p` to `n_p` ((H43)).
-/
import FH.HX_TZA

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
/-- the indicator of `P ≤ c` -/
def lc (c : ℝ) : ℝ → ℝ := fun t => if t ≤ c then 1 else 0
/-- lower bound of `d(B†X)` -/
lemma low_c {c : ℝ} (c0 : 0 < c) {ρ : SOp L} (st : IsState ρ) (X : SOp L) : c * (sn ρ X ^ 2 - sn ρ (gP L (lc c) * X) ^ 2) - 2 / Nn L * sn ρ X ^ 2 ≤ sn ρ ((bq 0)ᴴ * X) ^ 2 := by
  have N0 := Nn_pos (L := L)
  let h : ℝ → ℝ := fun t => max t 0 - c * (1 - lc c (max t 0))
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h, lc]; have := le_max_right t 0; split_ifs with k
    · linarith
    · push_neg at k; linarith
  have eP : gP L h = Pop (bS L) - (c:ℂ) • (1 - gP L (lc c)) := by
    have : gP L h = gP L fun t => t - c * (1 - lc c t) := by
      rw [gP_fn, gP_fn]; exact fnP_ext (opN_b 0) fun t t0 _ => by simp only [h]; rw [max_eq_left t0]
    have k : gP L (fun t => c * (1 - lc c t)) = (c:ℂ) • (1 - gP L (lc c)) := by
      rw [← gP_one, gP_fn (L := L) (fun _ => 1), gP_fn (L := L) (lc c), fnP_sub, gP_fn]
      unfold fnP; rw [fcal_def (P_he (bq 0)), fcal_def (P_he (bq 0)), ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; by_cases e : i = j
      · subst e; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; norm_num
      · simp [e]
    rw [this, ← gP_id, ← k, gP_fn, gP_fn, gP_fn, fnP_sub]
  have pos : 0 ≤ (ex ρ (Xᴴ * gP L h * X)).re := by
    have e : gP L h = (gP L fun t => Real.sqrt (h t))ᴴ * gP L fun t => Real.sqrt (h t) := by
      rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
    rw [e, show Xᴴ * ((gP L fun t => Real.sqrt (h t))ᴴ * gP L fun t => Real.sqrt (h t)) * X = ((gP L fun t => Real.sqrt (h t)) * X)ᴴ * ((gP L fun t => Real.sqrt (h t)) * X) by rw [conjTranspose_mul]; noncomm_ring]
    exact ex_sq_nn st _
  have lo2 : gP L (lc c) = (gP L (lc c))ᴴ * gP L (lc c) := by
    rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lc; split_ifs <;> simp
  have e1 : sn ρ (gP L (lc c) * X) ^ 2 = (ex ρ (Xᴴ * gP L (lc c) * X)).re := by
    rw [sn_sq st]; congr 2; nth_rewrite 3 [lo2]; rw [conjTranspose_mul]; noncomm_ring
  have cm : opN (brk (bq (0 : HI.Site L)) (bq 0)ᴴ) ≤ 2 / Nn L := by
    obtain ⟨M, hM, e⟩ := instP.br _ (bp_NP (0 : HI.Site L)) _ (bps_NP 0)
    rw [e]; refine (opN_smul' _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (instP.le _ hM)).trans (le_of_eq (by ring))
  have e2 : sn ρ ((bq 0)ᴴ * X) ^ 2 = (ex ρ (Xᴴ * gP L h * X)).re + c * (sn ρ X ^ 2 - sn ρ (gP L (lc c) * X) ^ 2) + (ex ρ (Xᴴ * brk (bq 0) (bq 0)ᴴ * X)).re := by
    rw [e1, sn_sq st, sn_sq st, eP]
    have : ((bq 0)ᴴ * X)ᴴ * ((bq 0)ᴴ * X) = Xᴴ * (Pop (bS L) - (c:ℂ) • (1 - gP L (lc c))) * X + (c:ℂ) • (Xᴴ * X - Xᴴ * gP L (lc c) * X) + Xᴴ * brk (bq 0) (bq 0)ᴴ * X := by
      unfold brk Pop; rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub]; noncomm_ring
    rw [this, ex_add', ex_add', ex_smul', ex_sub', Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re]
  have b := (Complex.abs_re_le_norm _).trans ((sn_cs3 st X (brk (bq 0) (bq 0)ᴴ) X).trans (mul_le_mul_of_nonneg_right cm (mul_nonneg (sn_nn _) (sn_nn _))))
  rw [← pow_two] at b; have := neg_abs_le (ex ρ (Xᴴ * brk (bq 0) (bq 0)ᴴ * X)).re
  rw [e2]; linarith

/-- the small modes, from (H24) -/
lemma h24_w {K : ℝ} (hh : HI.H24 (bS L) (Hm L μ) β K) {u : ℝ} (u0 : 0 < u) (u1 : u ≤ 1/2) : ∑ q ∈ Dk L u, sn (rG β (Hm L μ)) (bq q)ᴴ ^ 2 ≤ K * u^((1:ℝ)/2) := by
  have st := rG_state (Hm_h (L := L) μ) β
  refine le_trans ?_ (hh.2.2 u u0 u1)
  unfold Dk; rw [Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  by_cases h : 0 < pinf q ∧ pinf q ≤ u
  · rw [if_pos h, if_pos h, sn_sq st, conjTranspose_conjTranspose, gib_rG, gib_rG]
    exact le_add_of_nonneg_left (ex_sq_nn st _)
  · rw [if_neg h, if_neg h]
lemma rpow_s {s : ℝ} (hs : 0 < s) (n : ℕ) : (s^(2*n))^((1:ℝ)/2) = s^n := by
  rw [mul_comm, pow_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
/-- **(H38)** -/
lemma Rem_shell {ρ : SOp L} (st : IsState ρ) (s : ℝ) : ∑ p, sn ρ (Rem (ls s) p) ^ 2 ≤ ∑ q ∈ Dk L (s^32), sn ρ (bq q)ᴴ ^ 2 := by
  have N0 := Nn_pos (L := L)
  let c : HI.Site L → ℂ := fun q => if q = 0 then 0 else (ls s q : ℂ)
  let Y : HI.Site L → SOp L := fun x => ∑ q, chi (-q) x • (c q • (bq q)ᴴ)
  have e : ∀ p, Rem (ls s) p = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx x * Y x) := fun p => by
    have h1 : ∀ q, (if q = 0 then 0 else (ls s q : ℂ)) • (nq (p + q) * (bq q)ᴴ) = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx x * (chi (-q) x • (c q • (bq q)ᴴ))) := fun q => by
      unfold nq; rw [smul_mul_assoc, Finset.sum_mul, smul_comm, Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [chi_add', map_mul, ← chi_negl q x, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul]; congr 1; show c q * _ = _; ring
    unfold Rem; rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.smul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    show _ = conj (chi p x) • (nx x * ∑ q, _); rw [Finset.mul_sum, Finset.smul_sum]
  simp only [e]; rw [pars_b st, inv_mul_le_iff₀ N0]
  refine (Finset.sum_le_sum (g := fun x => sn ρ (Y x) ^ 2) fun x _ => pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (nx_le x))) 2).trans ?_
  have h2 : ∑ x, sn ρ (Y x) ^ 2 = Nn L * ∑ q, sn ρ (c (-q) • (bq (-q))ᴴ) ^ 2 := by
    rw [← pars_a st fun q => c (-q) • (bq (-q))ᴴ]; refine Finset.sum_congr rfl fun x _ => ?_
    congr 2; exact (Equiv.sum_comp (Equiv.neg (HI.Site L)) (fun q => chi (-q) x • (c q • (bq q)ᴴ))).symm.trans (Finset.sum_congr rfl fun q _ => by simp)
  rw [h2]; refine mul_le_mul_of_nonneg_left ?_ N0.le
  rw [show ∑ q, sn ρ (c (-q) • (bq (-q))ᴴ) ^ 2 = ∑ q, sn ρ (c q • (bq q)ᴴ) ^ 2 from Equiv.sum_comp (Equiv.neg (HI.Site L)) fun q => sn ρ (c q • (bq q)ᴴ) ^ 2]
  unfold Dk; rw [Finset.sum_filter]; refine Finset.sum_le_sum fun q _ => ?_
  rw [sn_smul st]
  by_cases z : q = 0
  · have : c q = 0 := if_pos z
    rw [this, norm_zero, zero_mul, zero_pow two_ne_zero]; split_ifs; exacts [sq_nonneg _, le_rfl]
  · have hc : c q = (ls s q : ℂ) := if_neg z
    rw [hc]; unfold ls; by_cases h : pinf q ≤ s^32
    · rw [if_pos h, if_pos ⟨pinf_p z, h⟩]; simp
    · rw [if_neg h, if_neg fun k => h k.2]; simp
lemma ls_sum {s : ℝ} (hs : 0 < s) : ∑ q : HI.Site L, ls s q ≤ 1 + 2 * (s^32)^2 * Nn L := by
  have h := card_disk (L := L) (show 0 < s^32 by positivity)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ls0]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) h)
  unfold ls; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2
  ext q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
  exact and_congr_left fun _ => ⟨pinf_p, fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h⟩
set_option maxHeartbeats 1000000 in
/-- the sums `Sp` -/
lemma Sp_bd {ρ : SOp L} (st : IsState ρ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/2) {p : HI.Site L} (hp : p ∈ Sh L (s^4)) (hg : 1 / Nn L ≤ (s^4)^2) :
    Sp ρ (ls s) p ^ 2 ≤ 60 * (s^4)^2 * (1 + Gs ρ) := by
  have N0 := Nn_pos (L := L); have G0 := Gs0 ρ
  set v := s^4 with hv
  have v0 : 0 < v := by positivity
  have hp := (Finset.mem_filter.mp hp).2
  have a1 : s^32 ≤ v / 4 := by
    have : s^32 = v * s^28 := by rw [hv]; ring
    have h2 : s^28 ≤ (1/2)^28 := pow_le_pow_left₀ hs.le hs1 28
    rw [this]; nlinarith [show ((1:ℝ)/2)^28 ≤ 1/4 by norm_num]
  have l0 : ∀ q, 0 ≤ ls s (L := L) q := fun q => by unfold ls; split_ifs <;> norm_num
  have l2 : ∀ q, ls s (L := L) q ^ 2 = ls s q := fun q => by unfold ls; split_ifs <;> norm_num
  have b1 : ∑ q, sn ρ (bq (-(p + q))) ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq ?_) (b_tot st)
    exact Equiv.sum_comp ((Equiv.addLeft p).trans (Equiv.neg _)) fun k => sn ρ (bq k) ^ 2
  have r1 : ∑ q, (ls s q * sn ρ (nq (p + q))) ^ 2 ≤ 2 * (2 * v)^2 * Gs ρ := by
    refine le_trans ?_ (low_mass ρ (v := 2 * v) (by positivity))
    unfold Dk; rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.addLeft p) (fun a => if 0 < pinf a ∧ pinf a ≤ 2 * v then sn ρ (nq a) ^ 2 else 0)]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [Equiv.coe_addLeft]
    by_cases h : pinf q ≤ s^32
    · have t1 := pinf_tri p q
      have t2 := pinf_tri (p + q) (-q); rw [add_neg_cancel_right, pinf_ng] at t2
      rw [if_pos ⟨by linarith, by linarith⟩]; unfold ls; rw [if_pos h, one_mul]
    · unfold ls; rw [if_neg h, zero_mul, zero_pow two_ne_zero]; split_ifs; exacts [sq_nonneg _, le_rfl]
  have b1' : 0 ≤ ∑ q, sn ρ (bq (-(p + q))) ^ 2 := Finset.sum_nonneg fun q _ => sq_nonneg _
  have t1 : (∑ q, ls s q * sn ρ (nq (p + q)) * sn ρ (bq (-(p + q)))) ^ 2 ≤ 8 * v^2 * Gs ρ := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul r1 b1 b1' (by positivity)).trans (le_of_eq (by ring)))
  have ll := ls_sum (L := L) hs
  have ll0 : 0 ≤ ∑ q : HI.Site L, ls s q := Finset.sum_nonneg fun q _ => l0 q
  have t2 : (∑ q, ls s q * sn ρ (bq (-(p + q)))) ^ 2 ≤ ∑ q : HI.Site L, ls s q := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [l2]; exact mul_le_of_le_one_right ll0 b1
  have i0 : 0 < 1 / Nn L := by positivity
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0, one_mul]; exact N1
  have v1 : v ≤ 1 / 16 := by have := pow_le_pow_left₀ hs.le hs1 4; rw [hv]; linarith [show ((1:ℝ)/2)^4 = 1/16 by norm_num]
  have t3 : 1 / Nn L * ∑ q : HI.Site L, ls s q ≤ 2 * v^2 := by
    have := mul_le_mul_of_nonneg_left ll i0.le
    have e : 1 / Nn L * (1 + 2 * (s^32)^2 * Nn L) = 1 / Nn L + 2 * (s^32)^2 := by field_simp
    have a2 := pow_le_pow_left₀ (by positivity) a1 2
    rw [e] at this; nlinarith
  have e : Sp ρ (ls s) p = ∑ q, ls s q * sn ρ (nq (p + q)) * sn ρ (bq (-(p + q))) + 1 / Nn L * ∑ q, ls s q * sn ρ (bq (-(p + q))) + 1 / Nn L * ∑ q : HI.Site L, ls s q := by
    unfold Sp; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ q, ls s q * sn ρ (nq (p + q)) * sn ρ (bq (-(p + q))) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / Nn L * ∑ q, ls s q * sn ρ (bq (-(p + q))) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / Nn L * ∑ q : HI.Site L, ls s q := ⟨_, rfl⟩
  have y2 : y^2 ≤ 2 * v^2 := by
    have h1 : y^2 ≤ (1 / Nn L)^2 * ∑ q : HI.Site L, ls s q := by rw [hy, mul_pow]; exact mul_le_mul_of_nonneg_left t2 (sq_nonneg _)
    have h2 : (1 / Nn L)^2 * ∑ q : HI.Site L, ls s q = 1 / Nn L * z := by rw [hz]; ring
    rw [h2] at h1; have : z ≤ 2 * v^2 := by rw [hz]; exact t3
    have := mul_le_mul_of_nonneg_left this i0.le; nlinarith [sq_nonneg v]
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z2 : z^2 ≤ v^2 := by
    have h1 : z ≤ v := by rw [← hz] at t3; nlinarith
    exact pow_le_pow_left₀ z0 h1 2
  rw [← hx] at t1; rw [← hx, ← hy, ← hz]
  have : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have vv := mul_nonneg (sq_nonneg v) G0
  nlinarith
/-- the lower threshold -/
def cc1 : ℝ := 0.0025
lemma cc1_eq : cc1 = 0.0025 := rfl
lemma cc1_pos : 0 < cc1 := by rw [cc1_eq]; norm_num
set_option maxHeartbeats 1000000 in
/-- the filter, (H43) -/
lemma low_n : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∀ ρ : SOp L, IsState ρ → (ex ρ (gP L lo)).re ≤ ((Nn L)^4)⁻¹ → ∑ p, sn ρ (gP L (lc cc1) * nq p) ^ 2 ≤ C / Nn L := by
  obtain ⟨C, hC, h⟩ := sepQ (φ := lc cc1) (φ' := fun t => 1 - lo t) (c0 := cc1) cc1_pos (fun a ha b hb => by
    have h1 : a ≤ cc1 := by by_contra k; exact ha (if_neg k)
    have h2 : ¬ b ≤ 0.005 := fun k => hb (by simp [lo, k])
    push_neg at h2; rw [abs_sub_comm]; exact le_trans (by have := cc1_eq; norm_num at this h2 ⊢; linarith) (le_abs_self _)) (fun t _ _ => by unfold lc; split_ifs <;> norm_num) (fun t _ _ => by show |1 - lo t| ≤ 1; unfold lo; split_ifs <;> norm_num) 1
  refine ⟨2 + 8 * C^2, by positivity, fun L _ ρ st hlo => ?_⟩
  have N0 := Nn_pos (L := L)
  have B1 := opN_b (0 : HI.Site L)
  have a1 : ∀ p : HI.Site L, sn ρ (gP L (lc cc1) * nq p) ^ 2 ≤ 2 * sn ρ (nq p * gP L lo) ^ 2 + 2 * (C * (2 * (Nn L)⁻¹)) ^ 2 := fun p => by
    have e : gP L (lc cc1) * nq p = gP L (lc cc1) * (nq p * gP L lo) + gP L (lc cc1) * nq p * gP L (fun t => 1 - lo t) := by
      have : gP L (fun t => 1 - lo t) = 1 - gP L lo := by rw [← gP_one, gP_fn (L := L) (fun _ => 1), gP_fn (L := L) lo, fnP_sub, gP_fn]
      rw [this]; noncomm_ring
    have o1 : opN (gP L (lc cc1)) ≤ 1 := by rw [gP_fn]; exact fnP_le B1 zero_le_one fun t _ _ => by unfold lc; split_ifs <;> norm_num
    have o2 := h _ (NP L) _ _ instP _ _ (instP.m 1 (nq_NP p))
    rw [pow_one, pow_one] at o2
    have k : sn ρ (gP L (lc cc1) * nq p) ≤ sn ρ (nq p * gP L lo) + C * (2 * (Nn L)⁻¹) := by
      nth_rewrite 1 [e]; exact (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) o1)) ((sn_le st _).trans o2))
    have := pow_le_pow_left₀ (sn_nn _) k 2
    nlinarith [sq_nonneg (sn ρ (nq p * gP L lo) - C * (2 * (Nn L)⁻¹))]
  have a2 : ∑ p, sn ρ (nq p * gP L lo) ^ 2 ≤ ((Nn L)^4)⁻¹ := by
    have e : ∀ p : HI.Site L, nq p * gP L lo = ((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi p x) • (nx x * gP L lo) := fun p => by
      unfold nq; rw [smul_mul_assoc, Finset.sum_mul]; simp only [smul_mul_assoc]
    have k : sn ρ (gP L lo) ^ 2 ≤ ((Nn L)^4)⁻¹ := by
      refine le_trans (le_of_eq ?_) hlo
      rw [sn_sq st, gP_fn, fnP_h, fnP_mul]; congr 2; congr 1; funext t; unfold lo; split_ifs <;> simp
    simp only [e]; rw [pars_b st fun x => nx x * gP L lo, inv_mul_le_iff₀ N0]
    refine (Finset.sum_le_sum (g := fun _ => ((Nn L)^4)⁻¹) fun x _ => (pow_le_pow_left₀ (sn_nn _) ((sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (nx_le x))) 2).trans k).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, card_N]
  refine (Finset.sum_le_sum fun p _ => a1 p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_N]
  have n4 : ((Nn L)^4)⁻¹ ≤ 1 / Nn L := by rw [one_div]; exact inv_anti₀ N0 (le_self_pow₀ N1 (by norm_num))
  have : (2 + 8 * C^2) / Nn L = 2 * (1 / Nn L) + Nn L * (2 * (C * (2 * (Nn L)⁻¹)) ^ 2) := by field_simp; ring
  rw [this]; linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.low_c
#print axioms FH.HX.Pm.Rem_shell
#print axioms FH.HX.Pm.Sp_bd
#print axioms FH.HX.Pm.low_n
