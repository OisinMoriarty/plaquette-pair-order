/-
FH.HX_XZ: the field `h16` of FH.R5_All REDUCED: `H1hypU` (H.1) and `H13x` (Theorem H.13, (H21)) give `H16x`, for every rank rule and every `M` with `M.Ok`.
Of the granted inputs only the window (J1), `ε ≤ em`, (H1) and (H21) are used.
-/
import FH.HX_XU
import FH.HX_XY
import FH.HX_XM
import FH.HX_TZC

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (lo Sh)

section K
variable {L : ℕ} [NeZero L] {ℓ : ℝ × ℝ → ℝ}
/-- the kernel of (H17) is the kernel of the field inequality -/
lemma fk_fker (a : ℝ) (p : HI.Site L) (e : Link L) (x : HI.Site L) : Pm.fk (lam ℓ a) p e x = fker ℓ a p e x := by
  unfold Pm.fk fker fgt; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
  unfold Pm.mk; by_cases h : q = 0
  · rw [if_pos h, if_pos h]; ring
  · have : HI.chi q (e.1 - x) = HI.chi q e.1 * conj (HI.chi q x) := by rw [sub_eq_add_neg, chi_add, chi_symm q (-x), chi_negl, chi_symm x q]
    rw [if_neg h, if_neg h, FH.HX.Pm.chi_e1, chi_add', this, map_mul]; ring
lemma lam_01 (hℓ : Profile ℓ) (a : ℝ) (q : HI.Site L) : 0 ≤ lam ℓ a q ∧ lam ℓ a q ≤ 1 := by
  unfold lam; split_ifs
  · norm_num
  · norm_num
  · exact hℓ.range _
lemma lam_dl (hL : 0 < (L:ℝ)) : (lam ℓ 0 : HI.Site L → ℝ) = Pm.dl := by
  funext q; unfold lam Pm.dl; rw [if_pos (show (0:ℝ) < 2 * Real.pi / L by positivity)]
lemma lam_Ct (hℓ : Profile ℓ) {s : ℝ} (hs : 0 < s) : Ct (lam ℓ (s^32) : HI.Site L → ℝ) s := by
  have a0 : 0 < s^32 := by positivity
  have mx : ∀ q : HI.Site L, max |pj q false / s^32| |pj q true / s^32| = pinf q / s^32 := fun q => by
    unfold pinf; rw [abs_div, abs_div, abs_of_pos a0, max_div_div_right a0.le]
  refine ⟨by unfold lam; rw [if_pos rfl], fun q => (lam_01 hℓ _ q).1, fun q => (lam_01 hℓ _ q).2, fun q h => ?_, fun q h => ?_⟩
  · by_cases q0 : q = 0
    · rw [(pinf_eq_zero q).mpr q0]; exact a0.le
    · unfold lam at h; rw [if_neg q0] at h
      by_cases c : s^32 < 2 * Real.pi / L
      · rw [if_pos c] at h; exact absurd rfl h
      · rw [if_neg c] at h
        by_contra k; push_neg at k
        exact h (hℓ.zero _ (by rw [mx, le_div_iff₀ a0]; linarith))
  · have q0 : q ≠ 0 := fun e => h (by unfold lam; rw [if_pos e])
    unfold lam at h; rw [if_neg q0] at h
    by_cases c : s^32 < 2 * Real.pi / L
    · have := pinf_grid (FH.HX.Pm.pinf_p q0); linarith
    · rw [if_neg c] at h
      by_contra k; push_neg at k
      exact h (hℓ.one _ (by rw [mx, div_le_iff₀ a0]; linarith))
end K

/-- (H21) of Theorem H.13 at one `(ε, L, β, μ)`: all admissible `(p,u)`, all offsets up to `N⁵` -/
def H13at (D : Local) (ℓ : ℝ × ℝ → ℝ) (CT2 : ℝ) (L : ℕ) [NeZero L] (ε μ β : ℝ) : Prop :=
  ∀ (p : HI.Site L) (u : ℝ), PU p u → ∀ f : Link L → HI.Site L → ℝ,
    (f = (fun e x => (fker ℓ (u^8) p e x).re) ∨ f = fun e x => (fker ℓ (u^8) p e x).im) →
    ∀ d : Link L → ℝ, (∀ e, |d e| ≤ (Nn L)^5) →
      chiF β (two (Hmu D L ε μ)) (FW D (Wfld f d)) ≤ CT2 * (Nn L + ∑ e, (HI.gib β (two (Hmu D L ε μ)) (Wfld f d e * Wfld f d e)).re)

section M
variable {D : Local} (hD : D.Good)
include hD
/-- the cut-off estimate for the density modes, (H43) -/
lemma sepN : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ L : ℕ, ∀ _ : NeZero L, ∀ p : HI.Site L, opN ((fnP (bp D.bF 0) (lc cc1) : FOp L) * nF' L p * fnP (bp D.bF 0) (fun t => 1 - lo t)) ≤ CS * (2 * (Nn L)⁻¹) := by
  obtain ⟨C, hC, h⟩ := sepQ (φ := lc cc1) (φ' := fun t => 1 - lo t) (c0 := cc1) cc1_pos (fun a ha b hb => by
    have h1 : a ≤ cc1 := by by_contra k; exact ha (if_neg k)
    have h2 : ¬ b ≤ 0.005 := fun k => hb (by simp [lo, k])
    push_neg at h2; rw [abs_sub_comm]; exact le_trans (by have := cc1_eq; norm_num at this h2 ⊢; linarith) (le_abs_self _)) (fun t _ _ => by unfold lc; split_ifs <;> norm_num) (fun t _ _ => by show |1 - lo t| ≤ 1; unfold lo; split_ifs <;> norm_num) 1
  refine ⟨3 * C, by positivity, fun L _ p => ?_⟩
  obtain ⟨M, hM, e⟩ := nF_NS hD p
  have o2 := h _ (NS D L) _ _ (inst hD (L := L)) _ _ ((inst hD (L := L)).m 1 hM)
  rw [pow_one, pow_one] at o2
  rw [e, mul_smul_comm, smul_mul_assoc]
  refine (opN_smul' _ _).trans ?_
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]; linarith
/-- the variance and the Green sum of H.16 in the terms of FH.HX_XU -/
lemma VG_eq (ε μ β : ℝ) (L : ℕ) [NeZero L] : letI := sysN hD (L := L) ε μ
    VarQ D L β ε μ = (Nn L)^2 * sn (rG β (Hs L (Fock L))) (nt (Fock L) (ex (rG β (Hs L (Fock L))) (nq (Fock L) (0 : HI.Site L))).re (0 : HI.Site L)) ^ 2 ∧
    Gcost D L β ε μ = Gs L (rG β (Hs L (Fock L))) := by
  letI I := sysN hD (L := L) ε μ
  have hN := Nn_pos (L := L)
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  constructor
  · show _ = (Nn L)^2 * sn (rG β (Hmu D L ε μ)) (nF' L 0 - (if (0 : HI.Site L) = 0 then (((ex (rG β (Hmu D L ε μ)) (nF' L 0)).re : ℝ):ℂ) else 0) • 1) ^ 2
    rw [if_pos rfl, nF'_0]
    unfold VarQ; rw [gib_rG, gib_rG]
    set ρ := rG β (Hmu D L ε μ)
    obtain ⟨q, hq⟩ : ∃ q, q = (ex ρ (Qop L)).re := ⟨_, rfl⟩
    have e0 : (ex ρ (((Nn L)⁻¹ : ℂ) • Qop L)).re = (Nn L)⁻¹ * q := by
      rw [ex_smul', show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, hq]
    have e1 : ((Nn L)⁻¹ : ℂ) • Qop L - ((((Nn L)⁻¹ * q : ℝ)):ℂ) • (1 : FOp L) = (((Nn L)⁻¹ : ℝ) : ℂ) • (Qop L - (q:ℂ) • 1) := by
      push_cast; rw [smul_sub, smul_smul]
    rw [e0, e1, sn_smul st, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hN).le, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hN.ne', one_pow, one_mul, sn_sq st, ← hq]
    have hQ : (Qop L - (q:ℂ) • 1 : FOp L)ᴴ = Qop L - (q:ℂ) • 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal, show (Qop L)ᴴ = Qop L from Qop_herm L]
    have e2 : (Qop L - (q:ℂ) • 1 : FOp L) * (Qop L - (q:ℂ) • 1) = Qop L * Qop L + (((-(2*q) : ℝ)):ℂ) • Qop L + ((q^2 : ℝ):ℂ) • 1 := by
      simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; push_cast; module
    rw [hQ, e2, ex_add', ex_add', ex_smul', ex_smul', ex_one st, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hq, Complex.one_re]; ring
  · show _ = ∑ p ∈ Finset.univ.erase (0 : HI.Site L), sn (rG β (Hmu D L ε μ)) (nF' L p) ^ 2 / kap2 p
    unfold Gcost
    rw [← Finset.sum_erase Finset.univ (a := (0 : HI.Site L)) (by rw [if_pos rfl])]
    refine Finset.sum_congr rfl fun p hp => ?_
    have p0 := Finset.ne_of_mem_erase hp
    have : npt D L β ε μ p = nF' L p := by
      unfold npt nF'; congr 1
      simp only [smul_sub]; rw [Finset.sum_sub_distrib]
      have z : ∑ x : HI.Site L, conj (HI.chi p x) = 0 := by rw [← map_sum, chi_sum_x, if_neg p0, map_zero]
      have : ∑ x : HI.Site L, conj (HI.chi p x) • ((((HI.gib β (Hmu D L ε μ) (Qop L)).re / Nn L : ℝ) : ℂ) • (1 : FOp L)) = 0 := by rw [← Finset.sum_smul, z, zero_smul]
      rw [this, sub_zero]
    rw [if_neg p0, this, gib_rG, ← sn_sq st]
set_option maxHeartbeats 2000000 in
/-- **Theorem H.16 for the electron model**, given (H1) and (H21) at the same parameters; all `β ≥ N` -/
theorem H16c {ℓ : ℝ × ℝ → ℝ} (hℓ : Profile ℓ) {CT CT2 : ℝ} (hCT : 0 ≤ CT) (hCT2 : 0 ≤ CT2) : ∃ C x1 : ℝ, 0 < x1 ∧ ∃ L1 : ℕ, ∀ ε, 0 < ε → ε ≤ x1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → L1 ≤ L → ∀ μ, |μ| ≤ x1 → ∀ β, Nn L ≤ β →
    (∀ j, H1at D CT ε μ β (hN L) L j) → H13at D ℓ CT2 L ε μ β → VarQ D L β ε μ + Gcost D L β ε μ ≤ C := by
  obtain ⟨K, hK, y1, hy, LK, H5⟩ := H15F hD hCT
  obtain ⟨cE, e1, hcE, he1, he1', HE⟩ := enB hD
  obtain ⟨CS, hCS, HS⟩ := sepN hD
  obtain ⟨C1, hC1, S1⟩ := FH.HX.Pm.sum_k1
  obtain ⟨Cf, hCf⟩ : ∃ Cf, Cf = 4 * C1 * (1 + CT2) := ⟨_, rfl⟩
  have Cf1 : 1 ≤ Cf := by rw [hCf]; nlinarith
  have K0 : 0 ≤ |K| := abs_nonneg K
  obtain ⟨C, hC, H⟩ := H16a cE |K| Cf CS hcE K0 Cf1 hCS
  refine ⟨C + C, min (min y1 e1) 1, lt_min (lt_min hy he1) one_pos, max LK (max 50 ⌈707 * (4 * C1)⌉₊), fun ε e0 el L nz hev hL μ hμ β hβ h1 h13 => ?_⟩
  have hN := Nn_pos (L := L)
  have L50 : 50 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have L50' : (50:ℝ) ≤ L := by exact_mod_cast L50
  have N2 : 2000 ≤ Nn L := by unfold Nn; nlinarith
  have Lc : 707 * (4 * C1) ≤ (Nn L)^4 := by
    have a : (707 * (4 * C1) : ℝ) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hL))
    have b : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
    exact a.trans (b.trans (le_self_pow₀ (by linarith) (by norm_num)))
  have m1 : |μ| ≤ 1 := hμ.trans (min_le_right _ _)
  have h24 := H5 ε e0 (el.trans ((min_le_left _ _).trans (min_le_left _ _))) L nz hev ((le_max_left _ _).trans hL) μ (hμ.trans ((min_le_left _ _).trans (min_le_left _ _))) β hβ h1
  have E := HE ε e0 (el.trans ((min_le_left _ _).trans (min_le_right _ _))) L nz hev (by omega) (by linarith) μ m1 β hβ
  have VG := VG_eq hD ε μ β L
  letI I := sysN hD (L := L) ε μ
  have h24' : HI.H24 (bs L (Fock L)) (Hs L (Fock L)) β |K| := ⟨h24.1, h24.2.1, fun u u0 u1 => (h24.2.2 u u0 u1).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))⟩
  have st : IsState (rG β (Hs L (Fock L))) := rG_state (Hmu_herm D L ε μ) β
  -- the field inequality for a cutoff
  have F : ∀ (ν : ℝ), |ν| ≤ 3 → ∀ (p : HI.Site L) (u : ℝ), PU p u → FI L (Fock L) β ν Cf (lam ℓ (u^8)) p := fun ν hν p u hp => by
    refine field_ineq (Cf := 4 * C1) (Kc := CT2) (hN.trans_le hβ) (by unfold lam; rw [if_pos rfl]) (fun q h => (FH.HX.Pm.kap2_p h).ne') (by linarith) hCT2 ?_ hν Lc (FH.HX.Pm.Cf_ok (S1 L nz) (fun q => (lam_01 hℓ _ q).1) (fun q => (lam_01 hℓ _ q).2)) h24.2.1 p ?_
    · rw [hCf, show (4 * C1 * (1 + CT2))^2 = (4 * C1)^2 * (1 + CT2)^2 by ring]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg CT2]) (sq_nonneg _)
    · intro f hf d hd
      refine h13 p u hp f ?_ d hd
      simpa only [fk_fker] using hf
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (ex (rG β (Hs L (Fock L))) (nq (Fock L) (0 : HI.Site L))).re := ⟨_, rfl⟩
  have ν3 : |ν| ≤ 3 := by rw [hν]; exact (Complex.abs_re_le_norm _).trans ((FH.HX.Pm.ex_le st _).trans (nF'_le (L := L) 0))
  have r := H L nz (Fock L) _ _ _ I β ν N2 hβ E h24' (HS L nz) hν ν3 (by have := F ν ν3 0 0 (Or.inr ⟨rfl, rfl⟩); rwa [zero_pow (by norm_num), lam_dl (by linarith)] at this)
    (fun s hs hs1 => ⟨lam ℓ (s^32), lam_Ct hℓ hs, fun p hp => by
      have hp := (Finset.mem_filter.mp hp).2
      have := F ν ν3 p (s^4) (Or.inl ⟨hp.1, hp.2, by
        have : s^4 ≤ (1/2)^4 := pow_le_pow_left₀ hs.le hs1 4
        linarith [show ((1:ℝ)/2)^4 ≤ 1/2 by norm_num]⟩)
      rwa [← pow_mul] at this⟩)
  rw [VG.1, VG.2, ← hν]; exact add_le_add r.2 r.1
end M

section F
open FH FHG FH.T.U FH.T.U.X
variable [FHGR.U.Item3]
/-- NAMED: Theorem H.13 (l. 2382) in the form of the fields `h1`, `h14` to `h16`: `C_T2` before the exponents, hypotheses `SupH` at the slope, both ranges of `β` -/
def H13x (rk : FHG.RankRule) (D : Local) (M : Model) (ℓ : ℝ × ℝ → ℝ) : Prop :=
  ∀ c Cβ, 0 < c → c < Cβ → ∃ CT2 ≥ 0, AtAl rk D M (fun L β => BLow L β ∨ BHigh c Cβ L β) fun L _ ε μ β => H13at D ℓ CT2 L ε μ β
/-- the statement `H_13` of FH.H_Stmt (constants of the text) gives `H13x` -/
theorem H13x_of {D : Local} (rk : FHG.RankRule) {M : Model} (hM : M.Ok) {ℓ : ℝ × ℝ → ℝ} (h : ∀ c Cβ, 0 < c → c < Cβ → ∃ CT2 ≥ 0, ∃ μs > 0, ∃ ε1 > 0, ∃ L1, H_13 D ℓ CT2 μs ε1 c Cβ L1) : H13x rk D M ℓ := by
  intro c Cβ hc hcC
  obtain ⟨CT2, h0, μs, hμ, ε1, hε, L1, h⟩ := h c Cβ hc hcC
  refine ⟨CT2, h0, fun F hF hτ => ⟨⟨2 * M.cμ / μs, fun _ _ _ _ => 0, ε1/2, by positivity⟩, fun q => ⟨max L1 1, fun ε ok L nz ev hL μ hS β hA hr => ?_⟩⟩⟩
  obtain ⟨-, m, hI, -⟩ := hS
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
  exact h ε ok.e.1 (lt_of_le_of_lt ok.e.2.2.2 (by show ε1/2 < ε1; linarith)) L nz ev ((le_max_left _ _).trans hL) β hA hr μ (mu_small hM hF.ok hμ (q := { q with ε := ε }) le_rfl ok L1' hI)
omit [FHGR.U.Item3] in
lemma Ok_mono {F : Fix3} {t t' : Thr} {q : Par} (h : q.Ok F t) (h1 : t'.Df0 ≤ t.Df0) (h2 : ∀ a b c d, t'.Rmin a b c d ≤ t.Rmin a b c d) (h3 : t.em ≤ t'.em) : q.Ok F t' :=
  ⟨⟨h1.trans h.Df.1, h.Df.2⟩, h.Λ, h.r, h.e0, ⟨h.R.1, (h2 _ _ _ _).trans h.R.2⟩, ⟨h.e.1, h.e.2.1, h.e.2.2.1, h.e.2.2.2.trans h3⟩⟩
/-- **the field `h16` from the field `h1` and Theorem H.13** -/
theorem H16x_of {D : Local} (hD : D.Good) (rk : FHG.RankRule) {M : Model} (hM : M.Ok) {ℓ : ℝ × ℝ → ℝ} (hℓ : Profile ℓ) (h1 : H1hypU rk D M) (h13 : H13x rk D M ℓ) : H16x rk D M := by
  intro c Cβ hc hcC
  obtain ⟨CT, hCT, h1⟩ := H1x_of h1
  have h1 := h1 c Cβ hc
  obtain ⟨CT2, hCT2, h13⟩ := h13 c Cβ hc hcC
  obtain ⟨C, x1, hx, LC, H⟩ := H16c hD hℓ hCT.le hCT2
  refine ⟨C, fun F hF hτ => ?_⟩
  obtain ⟨t1, h1⟩ := h1 F hF hτ
  obtain ⟨t2, h13⟩ := h13 F hF hτ
  refine ⟨⟨max (max t1.Df0 t2.Df0) (2 * M.cμ / x1), fun a b c d => max (t1.Rmin a b c d) (t2.Rmin a b c d), min (min t1.em t2.em) x1, lt_min (lt_min t1.pos t2.pos) hx⟩, fun q => ?_⟩
  obtain ⟨La, h1⟩ := h1 q
  obtain ⟨Lb, h13⟩ := h13 q
  refine ⟨max (max La Lb) (max LC (max 1 ⌈1/c⌉₊)), fun ε ok L nz ev hL μ hS β hA hr => ?_⟩
  have l1 : La ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have l2 : Lb ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have l3 : LC ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have l4 : 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have l5 : ⌈1/c⌉₊ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast l4
  have o1 := Ok_mono (t' := t1) ok ((le_max_left _ _).trans (le_max_left _ _)) (fun a b c d => le_max_left _ _) ((min_le_left _ _).trans (min_le_left _ _))
  have o2 := Ok_mono (t' := t2) ok ((le_max_right _ _).trans (le_max_left _ _)) (fun a b c d => le_max_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
  have hβ : Nn L ≤ β := by
    rcases hr with h | h
    · exact h.1
    · refine le_trans ?_ h.1
      have a : 1/c ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast l5)
      have b : (L:ℝ) ≤ Nn L := by unfold Nn; nlinarith
      have N1' : 1 ≤ Nn L := L1'.trans b
      rw [div_le_iff₀ hc] at a
      have : 1 ≤ Nn L * c := a.trans (mul_le_mul_of_nonneg_right b hc.le)
      have q2 : 1 ≤ c * (Nn L)^2 := by nlinarith
      calc Nn L = 1 * Nn L := (one_mul _).symm
        _ ≤ c * (Nn L)^2 * Nn L := mul_le_mul_of_nonneg_right q2 (by linarith)
        _ = _ := by ring
  have hI := hS.2.choose_spec.1
  exact H ε ok.e.1 (ok.e.2.2.2.trans (min_le_right _ _)) L nz ev l3 μ (mu_small hM hF.ok hx (q := { q with ε := ε }) (le_max_right _ _) ok L1' hI) β hβ
    (fun j => h1 ε o1 L nz ev l1 μ hS β hA hr j _ (Or.inl rfl)) (h13 ε o2 L nz ev l2 μ hS β hA hr)
/-- the instance of FH.R5_All, any prefix -/
theorem h16_modelP {D : Local} (hD : D.Good) (rk : FHG.RankRule) (pref) {ℓ : ℝ × ℝ → ℝ} (hℓ : Profile ℓ) (h1 : H1hypU rk D (FH.P.modelP D pref)) (h13 : H13x rk D (FH.P.modelP D pref) ℓ) : H16x rk D (FH.P.modelP D pref) := H16x_of hD rk (FH.P.modelP_Ok hD pref) hℓ h1 h13
end F
end FH.HX.Pe
#print axioms FH.HX.Pe.H16c
#print axioms FH.HX.Pe.H16x_of
#print axioms FH.HX.Pe.H13x_of
#print axioms FH.HX.Pe.h16_modelP
