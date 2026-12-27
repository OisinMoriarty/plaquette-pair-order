/-
FH.HX_XU: Theorem H.16 for an abstract system (`H16a`): bounds on the Green sum and the variance from (H24), the energy inputs `EnB`, the field inequality `FI` and the cut-off estimate; port of `FH.HX.Pm.H16p`.
-/
import FH.HX_XT

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3 N1 pinf0 pinf_p kap2_p kap2_lb kap2_ub Sh Dk pinf_g cc1 cc1_eq cc1_pos lc dyad lw_num)

section S
set_option maxHeartbeats 1000000 in
/-- **Theorem H.16 for an abstract system**: the Green sum and the variance are bounded by a constant that depends only on `cE, K, Cf, CS` -/
theorem H16a (cE K Cf CS : ℝ) (hcE : 1 ≤ cE) (hK : 0 ≤ K) (hCf : 1 ≤ Cf) (hCS : 0 ≤ CS) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (_ : NeZero L) (n : Type) (_ : Fintype n) (_ : DecidableEq n) (_ : Nonempty n) (_ : SysN L n) (β ν : ℝ),
    2000 ≤ Nn L → Nn L ≤ β → EnB L n β cE → HI.H24 (bs L n) (Hs L n) β K → (∀ p : HI.Site L, opN (gP L n (lc cc1) * nq n p * gP L n (fun t => 1 - lo t)) ≤ CS * (2 * (Nn L)⁻¹)) →
    ν = (ex (rG β (Hs L n)) (nq n (0 : HI.Site L))).re → |ν| ≤ 3 → FI L n β ν Cf Pm.dl (0 : HI.Site L) → (∀ s : ℝ, 0 < s → s ≤ 1/2 → ∃ lm : HI.Site L → ℝ, Ct lm s ∧ ∀ p ∈ Sh L (s^4), FI L n β ν Cf lm p) →
    Gs L (rG β (Hs L n)) ≤ C ∧ (Nn L)^2 * sn (rG β (Hs L n)) (nt n ν (0 : HI.Site L)) ^ 2 ≤ C := by
  obtain ⟨C2', hC2', S2'⟩ := FH.HX.Pm.sum_k2
  obtain ⟨C2, eC2⟩ : ∃ C2, C2 = 4 * C2' := ⟨_, rfl⟩
  have hC2 : 1 ≤ C2 := by linarith
  have S2 : ∀ L : ℕ, ∀ _ : NeZero L, ∀ s : ℝ, 0 < s → ∑ q ∈ Finset.univ.filter (fun q : HI.Site L => s^32/2 < pinf q), (pinf q ^ 2)⁻¹ ≤ C2 * (s^2)⁻¹ * Nn L := fun L _ s hs => by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => by positivity) ((S2' L inferInstance (s/2) (by positivity)).trans (le_of_eq (by rw [eC2]; field_simp; ring)))
    have h := (Finset.mem_filter.mp hq).2
    have e : (s/2)^32 = s^32 * (1/2)^32 := by ring
    have : s^32 * (1/2:ℝ)^32 ≤ s^32 * (1/2) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [e]; linarith⟩
  obtain ⟨C3, hC3, S3⟩ := FH.HX.Pm.sum_k3
  obtain ⟨C4, hC4⟩ : ∃ C4, C4 = 18 + 8 * CS^2 := ⟨_, rfl⟩
  have C40 : 0 ≤ C4 := by rw [hC4]; positivity
  have g1 : (1/2:ℝ)^(1/4:ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Kd, hKd⟩ : ∃ Kd, Kd = 1 / (1 - (1/2:ℝ)^(1/4:ℝ)) := ⟨_, rfl⟩
  have Kd0 : 0 < Kd := by rw [hKd]; exact one_div_pos.mpr (by linarith)
  obtain ⟨C1, hC1'⟩ : ∃ C1, C1 = Cf * (cE + 2) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C1 := by rw [hC1']; exact one_le_mul_of_one_le_of_one_le hCf (by linarith)
  obtain ⟨Cz, hCz⟩ : ∃ Cz, Cz = 1e18 * C1^2 * 64 := ⟨_, rfl⟩
  have Cz1 : 1 ≤ Cz := by rw [hCz]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 200000000000 * (C1 * C2 * Cz + K) := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = min (1/2) (1 / (3200 * (M * Kd))) := ⟨_, rfl⟩
  have s00 : 0 < s0 := by rw [hs0]; exact lt_min (by norm_num) (by positivity)
  have s01 : s0 ≤ 1/2 := by rw [hs0]; exact min_le_left _ _
  have s02 : 1600 * (M * Kd * s0) ≤ 1/2 := by
    have : s0 ≤ 1 / (3200 * (M * Kd)) := by rw [hs0]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 1600 * (296 / (s0^4)^2) + 6400 * C3 + 8 * C4 := ⟨_, rfl⟩
  have B0 : 0 < B := by rw [hB]; positivity
  refine ⟨Cz * (2 + 2 * B), by positivity, fun L _ n _ _ _ _ β ν N2 hβ eb hh hS hν hν1 F0 Fs => ?_⟩
  have N0 := Nn_pos (L := L)
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have hlo := h24_lo hh
  have ha : 0.02 ≤ (HI.gib β (Hs L n) (Pop (bs L n))).re := hh.2.1
  have zm := zero_mode eb hβ N2 hCf F0 ha hlo hν hν1
  have S4 := low_n (L := L) hCS st hS hlo
  have sh := fun s hs hs1 lm ct F hz => shell_A (L := L) (β := β) (s := s) (ν := ν) eb hβ hCf hC2 Cz1 hK hs hs1 (lm := lm) ct F (S2 L inferInstance s hs) hh hz
  simp only [← hC1', ← hC4] at zm S4 sh
  set ρ := rG β (Hs L n) with hρ
  have G0 := Gs0 (L := L) ρ
  have hz : (Nn L)^2 * sn ρ (nt n ν (0 : HI.Site L)) ^ 2 ≤ Cz * (1 + Gs L ρ) := by
    refine zm.trans ?_
    have := gp_dl (L := L) ρ ν
    have h2 : 1 + gp ρ ν Pm.dl (0 : HI.Site L) ≤ 64 * (1 + Gs L ρ) := by linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq (by rw [hCz]; ring))
  have k0 : ∀ q ∈ Finset.univ.erase (0 : HI.Site L), 0 < kap2 q := fun q hq => kap2_p (Finset.ne_of_mem_erase hq)
  -- low part
  have low : ∑ p ∈ Dk L (s0^4), sn ρ (Ap n p) ^ 2 / kap2 p ≤ M * Kd * (1 + Gs L ρ) * s0 := by
    have nn : ∀ q : HI.Site L, 0 ≤ sn ρ (Ap n q) ^ 2 / kap2 q := fun q => div_nonneg (sq_nonneg _) (le_trans (by positivity) (kap2_lb q))
    have := dyad (L := L) nn (γ := 1/4) (C := M * (1 + Gs L ρ)) (v0 := s0^4) (by norm_num) (by positivity) (fun v hv hv0 => by
      have e : (v^(1/4:ℝ))^4 = v := by rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
      have e0 : (s0^4)^(1/4:ℝ) = s0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul s00.le]; norm_num
      have p1 : v^(1/4:ℝ) ≤ s0 := by rw [← e0]; exact Real.rpow_le_rpow hv.le hv0 (by norm_num)
      obtain ⟨lm, ct, F⟩ := Fs (v^(1/4:ℝ)) (Real.rpow_pos_of_pos hv _) (p1.trans s01)
      have := sh (v^(1/4:ℝ)) (Real.rpow_pos_of_pos hv _) (p1.trans s01) lm ct F hz
      rw [e, ← hM] at this; exact this) (v := s0^4) (by positivity) le_rfl
    have e0 : (s0^4)^(1/4:ℝ) = s0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul s00.le]; norm_num
    rw [e0] at this; refine this.trans (le_of_eq ?_); rw [hKd]; ring
  have rt := r_tot (L := L) st hν1
  have rt' : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq n p) ^ 2 ≤ 36 := by
    refine le_trans (le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_univ_sum_of_nonneg fun p => sq_nonneg (sn ρ (nt n ν p)))) rt
    rw [nt_ne (Finset.ne_of_mem_erase hp)]
  have ce : ((Finset.univ.erase (0 : HI.Site L)).card : ℝ) ≤ Nn L := by
    rw [← card_N (L := L)]; exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0]; linarith
  have i0 : 0 < 1 / Nn L := by positivity
  have yt : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap n p) ^ 2 ≤ 74 := by
    have a : ∀ p : HI.Site L, sn ρ (Ap n p) ^ 2 ≤ 2 * sn ρ (nq n p) ^ 2 + 2 * (1 / Nn L)^2 := fun p => by
      have := pow_le_pow_left₀ (sn_nn _) (Ap_sn (n := n) st p).1 2; nlinarith [sq_nonneg (sn ρ (nq n p) - 1 / Nn L)]
    refine (Finset.sum_le_sum fun p _ => a p).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right ce (show 0 ≤ 2 * (1 / Nn L)^2 by positivity)
    have e : Nn L * (2 * (1 / Nn L)^2) = 2 * (1 / Nn L) := by field_simp
    rw [e] at this; linarith
  have ysum : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap n p) ^ 2 / kap2 p ≤ M * Kd * (1 + Gs L ρ) * s0 + 296 / (s0^4)^2 := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (Ap n p) ^ 2 / kap2 p ≤ (if pinf p ≤ s0^4 then sn ρ (Ap n p) ^ 2 / kap2 p else 0) + 4 / (s0^4)^2 * sn ρ (Ap n p) ^ 2 := fun p hp => by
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
  have Fs' : ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (gP L n (lc cc1) * nq n p) ^ 2 / kap2 p ≤ 4 * C4 := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (gP L n (lc cc1) * nq n p) ^ 2 / kap2 p ≤ 4 * Nn L * sn ρ (gP L n (lc cc1) * nq n p) ^ 2 := fun p hp => by
      have pp := pinf_p (Finset.ne_of_mem_erase hp)
      have k := inv_anti₀ i0 (pinf_g pp); rw [one_div, inv_inv] at k
      rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right ((ki p hp).trans (by linarith)) (sq_nonneg _)
    refine (Finset.sum_le_sum a).trans ?_
    rw [← Finset.mul_sum]
    have := (Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase (0 : HI.Site L)) fun p => sq_nonneg (sn ρ (gP L n (lc cc1) * nq n p))).trans S4
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by field_simp))
  have main : Gs L ρ ≤ 1600 * (M * Kd * (1 + Gs L ρ) * s0 + 296 / (s0^4)^2) + 1600 * (1 / Nn L)^2 * (4 * C3 * (Nn L)^2) + 2 * (4 * C4) := by
    have a : ∀ p ∈ Finset.univ.erase (0 : HI.Site L), sn ρ (nq n p) ^ 2 / kap2 p ≤ 1600 * (sn ρ (Ap n p) ^ 2 / kap2 p) + 1600 * (1 / Nn L)^2 * (kap2 p)⁻¹ + 2 * (sn ρ (gP L n (lc cc1) * nq n p) ^ 2 / kap2 p) := fun p hp => by
      have h1 := low_c (L := L) cc1_pos st (nq n p)
      have h2 := pow_le_pow_left₀ (sn_nn _) (Ap_sn (n := n) st p).2 2
      have h3 : 2 / Nn L ≤ 0.001 := by rw [div_le_iff₀ N0]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (sn ρ (nq n p)))
      have h5 : (sn ρ (Ap n p) + 1 / Nn L)^2 ≤ 2 * sn ρ (Ap n p)^2 + 2 * (1 / Nn L)^2 := by nlinarith [sq_nonneg (sn ρ (Ap n p) - 1 / Nn L)]
      rw [cc1_eq] at h1
      have h6 : sn ρ (nq n p) ^ 2 ≤ 1600 * sn ρ (Ap n p) ^ 2 + 1600 * (1 / Nn L)^2 + 2 * sn ρ (gP L n (lc 0.0025) * nq n p) ^ 2 := by
        obtain ⟨F, hF⟩ : ∃ F, F = sn ρ (gP L n (lc 0.0025) * nq n p) ^ 2 := ⟨_, rfl⟩
        have F0 : 0 ≤ F := by rw [hF]; exact sq_nonneg _
        rw [← hF] at h1 ⊢; exact lw_num h1 h2 h4 h5 F0 (sq_nonneg _)
      have := div_le_div_of_nonneg_right h6 (k0 p hp).le
      refine this.trans (le_of_eq ?_); rw [cc1_eq]; ring
    unfold Gs at *; refine (Finset.sum_le_sum a).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ysum (by norm_num)) (mul_le_mul_of_nonneg_left ks (by positivity))) (mul_le_mul_of_nonneg_left Fs' (by norm_num))
  have e1 : 1600 * (1 / Nn L)^2 * (4 * C3 * (Nn L)^2) = 6400 * C3 := by field_simp; ring
  rw [e1] at main
  have e2 := mul_le_mul_of_nonneg_right s02 (show 0 ≤ 1 + Gs L ρ by linarith)
  have GB : Gs L ρ ≤ 1 + 2 * B := by rw [hB]; linarith
  have z := hz.trans (mul_le_mul_of_nonneg_left (show 1 + Gs L ρ ≤ 2 + 2 * B by linarith) (show 0 ≤ Cz by linarith))
  refine ⟨?_, z⟩
  have := mul_le_mul_of_nonneg_right Cz1 (show 0 ≤ 2 + 2 * B by linarith); linarith
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.H16a
