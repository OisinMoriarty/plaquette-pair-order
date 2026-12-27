/-
FH.HX_TZC: Theorem H.16 for the pure model with a small field: `H16p`.
-/
import FH.HX_TZB

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

lemma sh_num1 {N s G g P R c e X C1 : ℝ} (N1 : 1 ≤ N) (hs : 0 < s) (hs1 : s ≤ 1/2) (G0 : 0 ≤ G) (hX : 1 ≤ X) (hC : 0 ≤ C1) (hg : 1 / N ≤ (s^4)^2)
    (h1 : c ≤ (s^4)^2 * N) (h2 : g ≤ 1000 * X * s^6 * (1 + G) * N) (h3 : P ≤ s^4 * ((s^4)^2 * N)) (h4 : R ≤ s^4 * ((s^4)^2 * N) + 2 * s^4 * G) (h5 : e ≤ (s^4)^2) :
    8000000 * C1 / N * (s^3 * (c + g) + (P + R + e) / s^3) ≤ 8000000 * C1 * (1004 * X * (1 + G) * s^9) := by
  have N0 : 0 < N := by linarith
  have a1 : 1 ≤ (s^4)^2 * N := by rwa [div_le_iff₀ N0] at hg
  have s4 : 0 < s^4 := by positivity
  have s41 : s^4 ≤ 1 := pow_le_one₀ hs.le (by linarith)
  have b1 : (P + R + e) / s^3 ≤ N * (s^9 * (3 + 2 * G)) := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : N * (s^9 * (3 + 2 * G)) * s^3 = 3 * (s^4 * ((s^4)^2 * N)) + 2 * s^4 * G * ((s^4)^2 * N) := by ring
    have e2 : 2 * s^4 * G ≤ 2 * s^4 * G * ((s^4)^2 * N) := le_mul_of_one_le_right (by positivity) a1
    have e3 : (s^4)^2 ≤ s^4 * ((s^4)^2 * N) := by
      have : (s^4)^2 = s^4 * s^4 := by ring
      rw [this]; refine mul_le_mul_of_nonneg_left ?_ s4.le
      have : s^4 * s^4 * N = (s^4)^2 * N := by ring
      rw [this]; linarith
    rw [e1]; linarith
  have b2 : s^3 * (c + g) ≤ N * (s^9 * (1 + 1000 * X * (1 + G))) := by
    have e1 : s^3 * (c + g) ≤ s^3 * ((s^4)^2 * N + 1000 * X * s^6 * (1 + G) * N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : s^11 ≤ s^9 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have e3 : s^3 * ((s^4)^2 * N + 1000 * X * s^6 * (1 + G) * N) = s^11 * N + s^9 * (1000 * X * (1 + G)) * N := by ring
    have e4 := mul_le_mul_of_nonneg_right e2 N0.le
    rw [e3] at e1; linarith
  have q : 4 + 2 * G ≤ 4 * X * (1 + G) := by nlinarith
  have b3 : s^3 * (c + g) + (P + R + e) / s^3 ≤ N * (1004 * X * (1 + G) * s^9) := by
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ N * s^9 by positivity); nlinarith
  have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 8000000 * C1 / N by positivity)
  refine this.trans (le_of_eq ?_); field_simp

lemma lw_num {r F b w y d q : ℝ} (h1 : 0.0025 * (r - F) - q * r ≤ b) (h2 : b ≤ w) (h4 : q * r ≤ 0.001 * r) (h5 : w ≤ 2 * y + 2 * d) (F0 : 0 ≤ F) (y0 : 0 ≤ r) : r ≤ 1600 * y + 1600 * d + 2 * F := by
  have : 0.0015 * r ≤ 2 * y + 2 * d + 0.0025 * F := by linarith
  by_contra k; push_neg at k; nlinarith
section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
lemma Ap_sn {ρ : SOp L} (st : IsState ρ) (p : HI.Site L) : sn ρ (Ap p) ≤ sn ρ (nq p) + 1 / Nn L ∧ sn ρ ((bq 0)ᴴ * nq p) ≤ sn ρ (Ap p) + 1 / Nn L := by
  have N0 := Nn_pos (L := L)
  have b := nq_bs (L := L) p 0; rw [zero_sub] at b
  have k : ∀ z : ℂ, ‖z‖ = 1 → sn ρ (z • ((Nn L)⁻¹ : ℂ) • (bq (-p))ᴴ) ≤ 1 / Nn L := fun z hz => by
    rw [sn_smul st, sn_smul st, hz, one_mul, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs _))
  have r0 := sn_nn (ρ := ρ) (nq p)
  constructor
  · have e : (Ap p : SOp L) = (bq 0)ᴴ * nq p + (1:ℂ) • ((Nn L)⁻¹ : ℂ) • (bq (-p))ᴴ := by rw [one_smul, ← b]; unfold Ap brk; abel
    rw [e]; exact (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left r0 (opN_bs 0))) (k 1 norm_one))
  · have e : (bq 0)ᴴ * nq p = (Ap p : SOp L) + (-1:ℂ) • ((Nn L)⁻¹ : ℂ) • (bq (-p))ᴴ := by rw [neg_one_smul, ← b]; unfold Ap brk; abel
    rw [e]; exact (sn_add st _ _).trans (add_le_add le_rfl (k (-1) (by simp)))
set_option maxHeartbeats 2000000 in
/-- **(H42)**, one shell with the Green weight -/
theorem shell_A (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) {C1 C2 Cz K s ν : ℝ} (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hCz : 1 ≤ Cz) (hK : 0 ≤ K) (hs : 0 < s) (hs1 : s ≤ 1/2)
    (h1 : ∑ q ∈ Finset.univ.erase (0 : HI.Site L), (pinf q)⁻¹ ≤ C1 * Nn L)
    (h2 : ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32 < pinf q), (pinf q ^ 2)⁻¹ ≤ C2 * (s^2)⁻¹ * Nn L)
    (hh : HI.H24 (bS L) (Hm L μ) β K) (hz : (Nn L)^2 * sn (rG β (Hm L μ)) (nt ν 0) ^ 2 ≤ Cz * (1 + Gs (rG β (Hm L μ)))) :
    ∑ p ∈ Sh L (s^4), sn (rG β (Hm L μ)) (Ap p) ^ 2 / kap2 p ≤ 200000000000 * (C1 * C2 * Cz + K) * (1 + Gs (rG β (Hm L μ))) * s := by
  have N0 := Nn_pos (L := L)
  have st := rG_state (Hm_h (L := L) μ) β
  have G0 := Gs0 (rG β (Hm L μ))
  have ha : 0.02 ≤ (HI.gib β (Hm L μ) (Pop (bS L))).re := hh.2.1
  have hw := fun (u : ℝ) (u0 : 0 < u) (u1 : u ≤ 1/2) => h24_w hh u0 u1
  have om := fun p hp => one_mode (L := L) (β := β) (μ := μ) hμ hβ (ν := ν) (lm := ls s) (Cf := 4 * C1) (ls0 s) (fun q => by unfold ls; split_ifs <;> norm_num) (fun q h => (kap2_p h).ne') (by linarith)
    (Cf_ok h1 (fun q => by unfold ls; split_ifs <;> norm_num) (fun q => by unfold ls; split_ifs <;> norm_num)) ha p hp (θ := s^3) (by positivity)
  set ρ := rG β (Hm L μ) with hρ
  set G := Gs ρ with hG
  have v0 : 0 < s^4 := by positivity
  by_cases ne : (Sh L (s^4)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]; positivity
  obtain ⟨p1, hp1⟩ := ne
  have hg : 1 / Nn L ≤ (s^4)^2 := by
    have h := (Finset.mem_filter.mp hp1).2
    have a : 0 < pinf p1 := by linarith
    exact (pinf_g a).trans (pow_le_pow_left₀ a.le h.2 2)
  have sub : Sh L (s^4) ⊆ Dk L (s^4) := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith, h.2⟩
  have v1 : s^4 ≤ 1/2 := by have := pow_le_pow_left₀ hs.le hs1 4; linarith [show ((1:ℝ)/2)^4 ≤ 1/2 by norm_num]
  have v32 : s^32 ≤ s^4 / 4 := by
    have : s^32 = s^4 * s^28 := by ring
    have h2 : s^28 ≤ (1/2)^28 := pow_le_pow_left₀ hs.le hs1 28
    rw [this]; nlinarith [show ((1:ℝ)/2)^28 ≤ 1/4 by norm_num]
  have pt : ∀ p ∈ Sh L (s^4), sn ρ (Ap p) ^ 2 ≤ 8000000 * C1 / Nn L * (s^3 * (1 + gp ρ ν (ls s) p) + (pinf p + sn ρ (nq p) + 1 / Nn L) / s^3) +
      (5000 * sn ρ (Rem (ls s) p) ^ 2 + 300000 * (s^4)^2 * (1 + G) * sn ρ (bq (-p))ᴴ ^ 2) := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    have o := om p (fun q hq e => by
      have : pinf q ≤ s^32 := by by_contra k; exact hq (if_neg k)
      have e' : pinf p = pinf q := by rw [show p = -q from eq_neg_of_add_eq_zero_left e, pinf_ng]
      linarith)
    have S := Sp_bd st hs hs1 hp hg
    have w := mul_le_mul_of_nonneg_right S (sq_nonneg (sn ρ (bq (-p))ᴴ))
    have t : (sn ρ (Rem (ls s) p) + Sp ρ (ls s) p * sn ρ (bq (-p))ᴴ) ^ 2 ≤ 2 * sn ρ (Rem (ls s) p) ^ 2 + 2 * (Sp ρ (ls s) p ^ 2 * sn ρ (bq (-p))ᴴ ^ 2) := by
      rw [← mul_pow]; nlinarith [sq_nonneg (sn ρ (Rem (ls s) p) - Sp ρ (ls s) p * sn ρ (bq (-p))ᴴ)]
    have e8 : 2000000 * (4 * C1) / Nn L = 8000000 * C1 / Nn L := by ring
    rw [e8] at o; refine o.trans (add_le_add le_rfl ?_)
    linarith
  have cd := Sh_card (L := L) v0
  have s1 := gp_shell (ρ := ρ) (ν := ν) hC2 hCz hs hs1 h2 hz hg
  have s2 : ∑ p ∈ Sh L (s^4), pinf p ≤ s^4 * ((s^4)^2 * Nn L) := by
    refine (Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left cd v0.le
  have s3 : ∑ p ∈ Sh L (s^4), sn ρ (nq p) ≤ s^4 * ((s^4)^2 * Nn L) + 2 * s^4 * G := by
    have a : ∀ p ∈ Sh L (s^4), sn ρ (nq p) ≤ s^4 + (s^4)⁻¹ * sn ρ (nq p) ^ 2 := fun p _ => by
      have : s^4 + (s^4)⁻¹ * sn ρ (nq p) ^ 2 - sn ρ (nq p) = (s^4)⁻¹ * ((s^4 - sn ρ (nq p) / 2)^2 + 3/4 * sn ρ (nq p)^2) := by field_simp; ring
      have q : 0 ≤ (s^4)⁻¹ * ((s^4 - sn ρ (nq p) / 2)^2 + 3/4 * sn ρ (nq p)^2) := by positivity
      linarith
    refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ((Sh L (s^4)).card : ℝ), ← Finset.mul_sum]
    have lm := (Finset.sum_le_sum_of_subset_of_nonneg sub fun p _ _ => sq_nonneg (sn ρ (nq p))).trans (low_mass ρ v0)
    have lm' := mul_le_mul_of_nonneg_left lm (inv_pos.mpr v0).le
    have e : (s^4)⁻¹ * (2 * (s^4)^2 * Gs ρ) = 2 * s^4 * G := by rw [← hG]; field_simp
    rw [e] at lm'; exact add_le_add (mul_le_mul_of_nonneg_left cd v0.le) lm'
  have s4 : ∑ p ∈ Sh L (s^4), 1 / Nn L ≤ (s^4)^2 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ N0]; exact cd
  have s5 : ∑ p ∈ Sh L (s^4), sn ρ (Rem (ls s) p) ^ 2 ≤ K * s^16 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg _).trans ((Rem_shell st s).trans ((hw _ (by positivity) (by linarith)).trans (le_of_eq ?_)))
    rw [show s^32 = s^(2*16) by norm_num, rpow_s hs]
  have s6 : ∑ p ∈ Sh L (s^4), sn ρ (bq (-p))ᴴ ^ 2 ≤ K * s^2 := by
    have e : ∑ p ∈ Sh L (s^4), sn ρ (bq (-p))ᴴ ^ 2 ≤ ∑ q ∈ Dk L (s^4), sn ρ (bq q)ᴴ ^ 2 := by
      unfold Sh Dk; rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (Equiv.neg _) (fun a => if 0 < pinf a ∧ pinf a ≤ s^4 then sn ρ (bq a)ᴴ ^ 2 else 0)]
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [Equiv.neg_apply, pinf_ng]
      by_cases h : s^4 / 2 < pinf q ∧ pinf q ≤ s^4
      · rw [if_pos h, if_pos ⟨by linarith [h.1], h.2⟩]
      · rw [if_neg h]; split_ifs; exacts [sq_nonneg _, le_rfl]
    refine e.trans ((hw _ v0 v1).trans (le_of_eq ?_))
    rw [show s^4 = s^(2*2) by norm_num, rpow_s hs]
  have tot : ∑ p ∈ Sh L (s^4), sn ρ (Ap p) ^ 2 ≤ 8000000 * C1 * (1004 * (C2 * Cz) * (1 + G) * s^9) + 305000 * K * (1 + G) * s^9 := by
    refine (Finset.sum_le_sum pt).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (sh_num1 N1 hs hs1 G0 (one_le_mul_of_one_le_of_one_le hC2 hCz) (by linarith) hg (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact cd) (by rw [show 1000 * (C2 * Cz) = 1000 * C2 * Cz by ring]; exact s1) s2 s3 s4) ?_
    have x1 : 300000 * (s^4)^2 * (1 + G) * ∑ p ∈ Sh L (s^4), sn ρ (bq (-p))ᴴ ^ 2 ≤ 300000 * (s^4)^2 * (1 + G) * (K * s^2) := mul_le_mul_of_nonneg_left s6 (by positivity)
    have x2 : s^10 ≤ s^9 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have x3 : s^16 ≤ s^9 := pow_le_pow_of_le_one hs.le (by linarith) (by norm_num)
    have x4 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ 300000 * (1 + G) * K by positivity)
    have x5 := mul_le_mul_of_nonneg_left x3 (show 0 ≤ 5000 * K by positivity)
    have x6 : 0 ≤ 5000 * K * G * s^9 := by positivity
    have x7 : 300000 * (s^4)^2 * (1 + G) * (K * s^2) = 300000 * (1 + G) * K * s^10 := by ring
    rw [x7] at x1; linarith
  have kl : ∀ p ∈ Sh L (s^4), sn ρ (Ap p) ^ 2 / kap2 p ≤ 16 / s^8 * sn ρ (Ap p) ^ 2 := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    have k1 : s^8 / 16 ≤ kap2 p := by
      have := pow_le_pow_left₀ (by positivity) h.1.le 2; have k := kap2_lb p
      have e : (s^4/2)^2 = s^8 / 4 := by ring
      rw [e] at this; linarith
    have k0 : 0 < kap2 p := lt_of_lt_of_le (by positivity) k1
    rw [div_eq_mul_inv, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := inv_anti₀ (by positivity) k1; rwa [inv_div] at this
  refine (Finset.sum_le_sum kl).trans ?_
  rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans ?_
  have e : 16 / s^8 * (8000000 * C1 * (1004 * (C2 * Cz) * (1 + G) * s^9) + 305000 * K * (1 + G) * s^9) = 128512000000 * (C1 * C2 * Cz * (1 + G) * s) + 4880000 * (K * (1 + G) * s) := by field_simp; ring
  rw [e]
  have y1 : 0 ≤ C1 * C2 * Cz * (1 + G) * s := by positivity
  have y2 : 0 ≤ K * (1 + G) * s := by positivity
  linarith
/-- the first hypothesis of (H24) in terms of `gP` -/
lemma h24_lo {K : ℝ} (hh : HI.H24 (bS L) (Hm L μ) β K) : (ex (rG β (Hm L μ)) (gP L lo)).re ≤ ((Nn L)^4)⁻¹ := by
  have h := hh.1; rw [gib_rG] at h
  refine le_trans (le_of_eq ?_) h
  have e : gP L lo = gP L fun t => if 0 ≤ t ∧ t ≤ mOrd/4 then (1:ℝ) else 0 := by
    rw [gP_fn, gP_fn]; refine fnP_ext (opN_b 0) fun t t0 _ => ?_
    · beta_reduce
      have : mOrd/4 = 0.005 := by unfold mOrd; norm_num
      unfold lo; rw [this]; by_cases k : t ≤ 0.005
      · rw [if_pos k, if_pos ⟨t0, k⟩]
      · rw [if_neg k, if_neg fun h => k h.2]
  rw [e]; unfold gP; congr 4; funext t; beta_reduce; by_cases k : 0 ≤ t ∧ t ≤ mOrd/4
  · rw [if_pos k, Complex.ofReal_one, if_pos k]
  · rw [if_neg k, Complex.ofReal_zero, if_neg k]
/-- the density -/
lemma nu_bd {ρ : SOp L} (st : IsState ρ) : 0 ≤ (ex ρ (nq (0 : HI.Site L))).re ∧ (ex ρ (nq (0 : HI.Site L))).re ≤ 1 := by
  have N0 := Nn_pos (L := L)
  constructor
  · have e : nq (0 : HI.Site L) = ((Nn L)⁻¹ : ℂ) • ∑ x, (bS L x)ᴴ * bS L x := by
      unfold nq; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [chi_symm, chi_zero, map_one, one_smul]; rfl
    rw [e, ex_smul', show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, ex_sum', Complex.re_sum]
    exact mul_nonneg (inv_pos.mpr N0).le (Finset.sum_nonneg fun x _ => ex_sq_nn st _)
  · exact (Complex.re_le_norm _).trans ((ex_le st _).trans (instP.le _ (nq_NP 0)))
set_option maxHeartbeats 1000000 in
/-- **Theorem H.16 for the pure model** (G.3 of the text: no failure, small field): the Green sum and the variance of the charge are bounded -/
theorem H16p : ∃ μ1 : ℝ, 0 < μ1 ∧ μ1 ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L1 : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ β μ : ℝ, |μ| ≤ μ1 → Nn L ≤ β →
    HI.H24 (bS L) (Hm L μ) β C ∧ Gs (rG β (Hm L μ)) ≤ C ∧ (Nn L)^2 * sn (rG β (Hm L μ)) (nt (ex (rG β (Hm L μ)) (nq 0)).re 0) ^ 2 ≤ C := by
  obtain ⟨μ1, m1, K, hK, L1, H⟩ := H15p
  obtain ⟨C1, hC1, S1⟩ := sum_k1
  obtain ⟨C2, hC2, S2⟩ := sum_k2
  obtain ⟨C3, hC3, S3⟩ := sum_k3
  obtain ⟨C4, hC4, S4⟩ := low_n
  have g1 : (1/2:ℝ)^(1/4:ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = 1 / (1 - (1/2:ℝ)^(1/4:ℝ)) := ⟨_, rfl⟩
  have Kd0 : 0 < Kd := by rw [hKd]; exact one_div_pos.mpr (by linarith)
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = 1e18 * (4*C1)^2 * 64 := ⟨_, rfl⟩
  have Cz1 : 1 ≤ Cz := by rw [hCz]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 200000000000 * (C1 * C2 * Cz + K) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = min (1/2) (1 / (3200 * (M * Kd))) := ⟨_, rfl⟩
  have s00 : 0 < s0 := by rw [hs0]; exact lt_min (by norm_num) (by positivity)
  have s01 : s0 ≤ 1/2 := by rw [hs0]; exact min_le_left _ _
  have s02 : 1600 * (M * Kd * s0) ≤ 1/2 := by
    have : s0 ≤ 1 / (3200 * (M * Kd)) := by rw [hs0]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 1600 * (40 / (s0^4)^2) + 6400 * C3 + 8 * C4 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  refine ⟨min μ1 1, lt_min m1 one_pos, min_le_right _ _, max (K+1) (Cz * (2 + 2 * B)), lt_max_of_lt_left (by linarith), max L1 50, fun L _ ev hL β μ hμ hβ => ?_⟩
  have hh := H L inferInstance ev ((le_max_left _ _).trans hL) β μ (hμ.trans (min_le_left _ _)) hβ
  have hμ1 : |μ| ≤ 1 := hμ.trans (min_le_right _ _)
  have N0 := Nn_pos (L := L)
  have N2 : 2000 ≤ Nn L := by
    have : (50:ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    unfold Nn; nlinarith
  have st := rG_state (Hm_h (L := L) μ) β
  have hlo := h24_lo hh
  have ha : 0.02 ≤ (HI.gib β (Hm L μ) (Pop (bS L))).re := hh.2.1
  have nb := nu_bd (L := L) st
  have zm := zero_mode hμ1 hβ N2 (fun q h => (kap2_p h).ne') (show 1 ≤ 4 * C1 by linarith) (Cf_ok (S1 L inferInstance) (fun q => by unfold dl; split_ifs <;> norm_num) (fun q => by unfold dl; split_ifs <;> norm_num)) ha hlo rfl nb.1 nb.2
  have sh := fun s hs hs1 hz => shell_A (L := L) (β := β) (μ := μ) (s := s) (ν := (ex (rG β (Hm L μ)) (nq 0)).re) hμ1 hβ hC1 hC2 Cz1 hK hs hs1 (S1 L inferInstance) (S2 L inferInstance s hs) hh hz
  set ρ := rG β (Hm L μ) with hρ
  have G0 := Gs0 ρ
  have hz : (Nn L)^2 * sn ρ (nt (ex ρ (nq 0)).re 0) ^ 2 ≤ Cz * (1 + Gs ρ) := by
    refine zm.trans ?_
    have := gp_dl ρ (ex ρ (nq 0)).re
    have h2 : 1 + gp ρ (ex ρ (nq 0)).re dl 0 ≤ 64 * (1 + Gs ρ) := by linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by rw [hCz]; ring))
  have k0 : ∀ q ∈ Finset.univ.erase (0 : HI.Site L), 0 < kap2 q := fun q hq => kap2_p (Finset.ne_of_mem_erase hq)
  -- low part
  have low : ∑ p ∈ Dk L (s0^4), sn ρ (Ap p) ^ 2 / kap2 p ≤ M * Kd * (1 + Gs ρ) * s0 := by
    have nn : ∀ q : HI.Site L, 0 ≤ sn ρ (Ap q) ^ 2 / kap2 q := fun q => div_nonneg (sq_nonneg _) (le_trans (by positivity) (kap2_lb q))
    have := dyad (L := L) nn (γ := 1/4) (C := M * (1 + Gs ρ)) (v0 := s0^4) (by norm_num) (by positivity) (fun v hv hv0 => by
      have e : (v^(1/4:ℝ))^4 = v := by rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
      have e0 : (s0^4)^(1/4:ℝ) = s0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul s00.le]; norm_num
      have p1 : v^(1/4:ℝ) ≤ s0 := by rw [← e0]; exact Real.rpow_le_rpow hv.le hv0 (by norm_num)
      have := sh (v^(1/4:ℝ)) (Real.rpow_pos_of_pos hv _) (p1.trans s01) hz
      rw [e, ← hM] at this; exact this) (v := s0^4) (by positivity) le_rfl
    have e0 : (s0^4)^(1/4:ℝ) = s0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul s00.le]; norm_num
    rw [e0] at this; refine this.trans (le_of_eq ?_); rw [hKd]; ring
  have rt := r_tot (L := L) st nb.1 nb.2
  have rt' : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq p) ^ 2 ≤ 4 := by
    refine le_trans (le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg (sn ρ (nt (ex ρ (nq 0)).re p)))) rt
    rw [nt_ne (Finset.ne_of_mem_erase hp)]
  have ce : ((Finset.univ.erase (0 : HI.Site L)).card : ℝ) ≤ Nn L := by
    rw [← card_N (L := L)]; exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0]; linarith
  have i0 : 0 < 1 / Nn L := by positivity
  have yt : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap p) ^ 2 ≤ 10 := by
    have a : ∀ p : HI.Site L, sn ρ (Ap p) ^ 2 ≤ 2 * sn ρ (nq p) ^ 2 + 2 * (1 / Nn L)^2 := fun p => by
      have := pow_le_pow_left₀ (sn_nn _) (Ap_sn st p).1 2; nlinarith [sq_nonneg (sn ρ (nq p) - 1 / Nn L)]
    refine (Finset.sum_le_sum fun p _ => a p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right ce (show 0 ≤ 2 * (1 / Nn L)^2 by positivity)
    have e : Nn L * (2 * (1 / Nn L)^2) = 2 * (1 / Nn L) := by field_simp
    rw [e] at this; linarith
  have ysum : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap p) ^ 2 / kap2 p ≤ M * Kd * (1 + Gs ρ) * s0 + 40 / (s0^4)^2 := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap p) ^ 2 / kap2 p ≤ (if pinf p ≤ s0^4 then sn ρ (Ap p) ^ 2 / kap2 p else 0) + 4 / (s0^4)^2 * sn ρ (Ap p) ^ 2 := fun p hp => by
      split_ifs with h
      · exact le_add_of_nonneg_right (by positivity)
      · push_neg at h; rw [zero_add, div_eq_mul_inv, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := inv_anti₀ (by positivity) ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le 2) (by norm_num)).trans (kap2_lb p))
        rwa [inv_div] at this
    refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    refine add_le_add (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) low) ((mul_le_mul_of_nonneg_left yt (by positivity)).trans (le_of_eq (by ring)))
    ext q; simp only [Dk, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact and_congr_left fun _ => ⟨pinf_p, fun h e => by rw [e, (pinf_eq_zero _).mpr rfl] at h; exact lt_irrefl _ h⟩
  have ki : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), (kap2 p)⁻¹ ≤ 4 * (pinf p ^ 2)⁻¹ := fun p hp => by
    have pp := pinf_p (Finset.ne_of_mem_erase hp)
    have := inv_anti₀ (by positivity) (kap2_lb p); rw [inv_div] at this; rwa [← div_eq_mul_inv]
  have ks : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), (kap2 p)⁻¹ ≤ 4 * C3 * (Nn L)^2 := by
    refine (Finset.sum_le_sum ki).trans ?_; rw [← Finset.mul_sum]; have := S3 L inferInstance; linarith
  have Fs : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (gP L (lc cc1) * nq p) ^ 2 / kap2 p ≤ 4 * C4 := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (gP L (lc cc1) * nq p) ^ 2 / kap2 p ≤ 4 * Nn L * sn ρ (gP L (lc cc1) * nq p) ^ 2 := fun p hp => by
      have pp := pinf_p (Finset.ne_of_mem_erase hp)
      have k := inv_anti₀ i0 (pinf_g pp); rw [one_div, inv_inv] at k
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right ((ki p hp).trans (by linarith)) (sq_nonneg _)
    refine (Finset.sum_le_sum a).trans ?_
    rw [← Finset.mul_sum]
    have := (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase (0 : HI.Site L)) fun p => sq_nonneg (sn ρ (gP L (lc cc1) * nq p))).trans (S4 L inferInstance ρ st hlo)
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by field_simp))
  have main : Gs ρ ≤ 1600 * (M * Kd * (1 + Gs ρ) * s0 + 40 / (s0^4)^2) + 1600 * (1 / Nn L)^2 * (4 * C3 * (Nn L)^2) + 2 * (4 * C4) := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq p) ^ 2 / kap2 p ≤ 1600 * (sn ρ (Ap p) ^ 2 / kap2 p) + 1600 * (1 / Nn L)^2 * (kap2 p)⁻¹ + 2 * (sn ρ (gP L (lc cc1) * nq p) ^ 2 / kap2 p) := fun p hp => by
      have h1 := low_c cc1_pos st (nq p)
      have h2 := pow_le_pow_left₀ (sn_nn _) (Ap_sn st p).2 2
      have h3 : 2 / Nn L ≤ 0.001 := by rw [div_le_iff₀ N0]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (sn ρ (nq p)))
      have h5 : (sn ρ (Ap p) + 1 / Nn L)^2 ≤ 2 * sn ρ (Ap p)^2 + 2 * (1 / Nn L)^2 := by nlinarith [sq_nonneg (sn ρ (Ap p) - 1 / Nn L)]
      rw [cc1_eq] at h1
      have h6 : sn ρ (nq p) ^ 2 ≤ 1600 * sn ρ (Ap p) ^ 2 + 1600 * (1 / Nn L)^2 + 2 * sn ρ (gP L (lc 0.0025) * nq p) ^ 2 := by
        obtain ⟨F, hF⟩ : ∃ F, F = sn ρ (gP L (lc 0.0025) * nq p) ^ 2 := ⟨_, rfl⟩
        have F0 : 0 ≤ F := by rw [hF]; exact sq_nonneg _
        rw [← hF] at h1 ⊢; exact lw_num h1 h2 h4 h5 F0 (sq_nonneg _)
      have := div_le_div_of_nonneg_right h6 (k0 p hp).le
      refine this.trans (le_of_eq ?_); rw [cc1_eq]; ring
    unfold Gs at *; refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ysum (by norm_num)) (mul_le_mul_of_nonneg_left ks (by positivity))) (mul_le_mul_of_nonneg_left Fs (by norm_num))
  have e1 : 1600 * (1 / Nn L)^2 * (4 * C3 * (Nn L)^2) = 6400 * C3 := by field_simp; ring
  rw [e1] at main
  have e2 := mul_le_mul_of_nonneg_right s02 (show 0 ≤ 1 + Gs ρ by linarith)
  have GB : Gs ρ ≤ 1 + 2 * B := by rw [hB]; linarith
  have mm := le_max_right (K+1) (Cz * (2 + 2 * B))
  refine ⟨⟨hh.1, hh.2.1, fun u u0 u1 => (hh.2.2 u u0 u1).trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (Real.rpow_nonneg u0.le _))⟩, le_trans ?_ mm, hz.trans (le_trans (mul_le_mul_of_nonneg_left (show 1 + Gs ρ ≤ 2 + 2 * B by linarith) (show 0 ≤ Cz by linarith)) mm)⟩
  have := mul_le_mul_of_nonneg_right Cz1 (show 0 ≤ 2 + 2 * B by linarith); linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.H16p
#print axioms FH.HX.Pm.shell_A
