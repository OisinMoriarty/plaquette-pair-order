/-
FH.HX_TG: (H31), (H32) for one wedge of momenta in the pure model: `wedge_core`.
-/
import FH.HX_TF
import FH.HR_I5

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section W
variable {L : ℕ} [NeZero L]
lemma cG_le (W : Finset (Site L)) (l : ℝ) : ∑ i : Ix L, ‖cG W l i‖ ≤ 1 + 2 * Nn L * |l| := by
  rw [sumI]
  have t : ∀ q : Site L, ‖cG W l (some (q, true))‖ + ‖cG W l (some (q, false))‖ ≤ 2 * |l| := fun q => by
    simp only [cG]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    · rw [norm_zero, add_zero]; positivity
  have := Finset.sum_le_sum fun q (_ : q ∈ (Finset.univ : Finset (Site L))) => t q
  rw [Finset.sum_const, nsmul_eq_mul, card_N] at this
  have : ‖cG W l none‖ = 1 := norm_one
  linarith
lemma opN_G (g : SOp L) (g1 : opN g ≤ 1) (W : Finset (Site L)) (l : ℝ) : opN (fam (Xg g) (Yg g) (cG W l)) ≤ 1 + 2 * Nn L * |l| := by
  refine le_trans ?_ (cG_le W l)
  unfold fam; refine (opN_sum _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (opN_smul' _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  refine (opN_kron _ _).trans (mul_le_one₀ ?_ (opN_nonneg _) ?_)
  · exact (opN_mul _ _).trans (mul_le_one₀ (Af_le i) (opN_nonneg _) g1)
  · exact (opN_mul _ _).trans (mul_le_one₀ (Af_le' i) (opN_nonneg _) g1)
/-- the logarithm -/
lemma log_small {N R d l β : ℝ} {Lr : ℝ} (hL : 1 ≤ Lr) (hN : N = Lr^2) (hβ : N ≤ β) (R0 : 0 ≤ R) (hR : R ≤ 1 + 2 * N * |l|) (hd : (1 + l^2) * (N⁻¹)^10 ≤ d) :
    β⁻¹ * Real.log (R^2 / d) ≤ 32 * Lr⁻¹ := by
  have L0 : 0 < Lr := by linarith
  have N0 : 0 < N := by rw [hN]; positivity
  have N1 : 1 ≤ N := by rw [hN]; exact one_le_pow₀ hL
  have β0 : 0 < β := N0.trans_le hβ
  have l1 : 0 < 1 + l^2 := by positivity
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have a : R^2 / d ≤ 8 * N^12 := by
    rw [div_le_iff₀ d0]
    have r2 : R^2 ≤ 8 * N^2 * (1 + l^2) := by
      refine (pow_le_pow_left₀ R0 hR 2).trans ?_
      have : (|l|)^2 = l^2 := sq_abs l
      have h1 : 1 ≤ N^2 := one_le_pow₀ N1
      nlinarith [sq_nonneg (1 - 2 * N * |l|), sq_nonneg l]
    refine r2.trans ?_
    calc 8 * N^2 * (1 + l^2) = 8 * N^12 * ((1 + l^2) * (N⁻¹)^10) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
  have b : Real.log (R^2 / d) ≤ 32 * Lr := by
    rcases R0.eq_or_lt with z | z
    · rw [← z]; simp; positivity
    have := Real.log_le_log (by positivity) a
    refine this.trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hN, Real.log_pow]
    have e8 : Real.log 8 ≤ 7 := by have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num); linarith
    have eL := Real.log_le_sub_one_of_pos L0
    push_cast; linarith
  calc β⁻¹ * Real.log (R^2 / d) ≤ β⁻¹ * (32 * Lr) := mul_le_mul_of_nonneg_left b (inv_pos.mpr β0).le
    _ ≤ N⁻¹ * (32 * Lr) := mul_le_mul_of_nonneg_right (inv_anti₀ N0 hβ) (by positivity)
    _ = _ := by rw [hN]; field_simp
/-- difference of the two densities -/
lemma d_diff {β μ : ℝ} {g : SOp L} (q : Site L) : |dG β (Hm L μ) (bp (bS L) q * g) - dG β (Hm L μ) ((bp (bS L) q)ᴴ * g)| ≤ 2 / Nn L * dG β (Hm L μ) g := by
  have st := rG_state (Hm_h (L := L) μ) β
  set b := bp (bS L) q
  have e : dG β (Hm L μ) (b * g) - dG β (Hm L μ) (bᴴ * g) = (ex (rG β (Hm L μ)) (gᴴ * (brk bᴴ b) * g)).re := by
    unfold dG; rw [gib_rG, gib_rG, ← Complex.sub_re, ← ex_sub']; congr 2
    unfold brk; simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_sub, sub_mul, mul_assoc]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((sn_cs3 st g _ g).trans ?_)
  have c : opN (brk bᴴ b) ≤ 2 / Nn L := by
    have := ((instP (L := L)).m 1 (bp_NP q)).2 _ (bps_NP q)
    have := this.op; rw [pow_one, ← div_eq_mul_inv] at this; exact this
  have s2 : sn (rG β (Hm L μ)) g * sn (rG β (Hm L μ)) g = dG β (Hm L μ) g := by rw [← pow_two, sn_sq st]; unfold dG; rw [gib_rG]
  rw [s2]; exact mul_le_mul_of_nonneg_right c (dG_nn _)

/-- the arithmetic of one wedge -/
theorem wedge_num {ι : Type} (W : Finset ι) (a a' J σ : ι → ℝ) {C0 p M m N u D E2 ℓ b : ℝ} (hC0 : 1 ≤ C0) (p0 : 0 < p) (M1 : 1 ≤ M) (m0 : 0 < m) (m1 : m ≤ 1) (mM : m * M = 1) (hNM : N = M^8) (hN : 0 < N)
    (hu : 0 < u) (hu2 : u ≤ 1/2) (uM : 1 ≤ u * M^4) (hJ0 : ∀ q, 0 ≤ J q) (hJ : ∑ q ∈ W, J q ≤ 2) (ap : ∀ q ∈ W, 0 < a q) (a'l : ∀ q ∈ W, a q / 2 ≤ a' q ∧ a' q ≤ 3 / 2 * a q)
    (hsn : ∀ q ∈ W, u / 4 ≤ σ q) (hcard : (W.card : ℝ) ≤ u^2 * N) (hD : D = ∑ q ∈ W, 2 * (a q * a' q))
    (hE2 : E2 = ∑ q ∈ W, 2 * (p * (2 * C0 * m^8 + C0 * m^7 * Real.sqrt (J q)) * a q + a' q * (p * (2 * C0 * m^8 + C0 * m^7 * Real.sqrt (J q)))))
    (hℓ : ℓ = (C0 + 32) * m^4) (hb : b = m^6 * ∑ q ∈ W, 4 * N * (σ q) * (a q * a' q))
    (key : ∀ l : ℝ, 0 ≤ (p^2 * ℓ + 2 * p * (p * (C0 * m^7))) - 2 * l * b + l^2 * (D * ℓ + E2)) :
    ∑ q ∈ W, a q ≤ 3 * (40 * (3 * C0 + 32)^2) * Real.sqrt u * p := by
  have hM : 0 < M := by linarith
  set η := fun q => 2 * C0 * m^8 + C0 * m^7 * Real.sqrt (J q) with hη
  have η0 : ∀ q, 0 ≤ η q := fun q => by have := Real.sqrt_nonneg (J q); simp only [hη]; positivity
  have ℓ0 : 0 ≤ ℓ := by rw [hℓ]; positivity
  have a'0 : ∀ q ∈ W, 0 ≤ a' q := fun q hq => by linarith [ap q hq, (a'l q hq).1]
  have D0 : 0 ≤ D := by
    rw [hD]; exact Finset.sum_nonneg fun q hq => mul_nonneg (by norm_num) (mul_nonneg (ap q hq).le (a'0 q hq))
  have E20 : 0 ≤ E2 := by
    rw [hE2]; refine Finset.sum_nonneg fun q hq => ?_
    have h1 := ap q hq; have h2 := a'0 q hq; have h3 := η0 q
    show 0 ≤ 2 * (p * η q * a q + a' q * (p * η q)); positivity
  have dc := discr (a := p^2 * ℓ + 2 * p * (p * (C0 * m^7))) (b := b) (c := D * ℓ + E2) (by positivity) key
  -- normalise
  set x := fun q => a q / p with hx
  have ax : ∀ q, a q = p * x q := fun q => by simp only [hx]; field_simp
  set I := ∑ q ∈ W, x q with hI
  set S := ∑ q ∈ W, x q ^ 2 with hS
  have x0 : ∀ q ∈ W, 0 ≤ x q := fun q hq => div_nonneg (ap q hq).le p0.le
  have I0 : 0 ≤ I := Finset.sum_nonneg x0
  have S0 : 0 ≤ S := Finset.sum_nonneg fun q _ => sq_nonneg _
  have f1 : D ≤ 3 * p^2 * S := by
    rw [hD, hS, Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
    have := mul_le_mul_of_nonneg_left (a'l q hq).2 (ap q hq).le
    calc 2 * (a q * a' q) ≤ 2 * (a q * (3/2 * a q)) := by linarith
      _ = _ := by rw [ax]; ring
  have f2 : E2 ≤ p^2 * (10 * C0 * m^8 * I + 10 * C0 * m^7 * Real.sqrt S) := by
    have e1 : E2 ≤ p^2 * (5 * ∑ q ∈ W, η q * x q) := by
      rw [hE2, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
      have := mul_le_mul_of_nonneg_right (a'l q hq).2 (mul_nonneg p0.le (η0 q))
      calc _ ≤ 2 * (p * η q * a q + 3/2 * a q * (p * η q)) := by linarith
        _ = _ := by rw [ax]; ring
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e2 : ∑ q ∈ W, η q * x q = 2 * C0 * m^8 * I + C0 * m^7 * ∑ q ∈ W, Real.sqrt (J q) * x q := by
      rw [hI, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by simp only [hη]; ring
    have e3 : ∑ q ∈ W, Real.sqrt (J q) * x q ≤ 2 * Real.sqrt S := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have c := Finset.sum_mul_sq_le_sq_mul_sq W (fun q => Real.sqrt (J q)) x
      have j2 : ∑ q ∈ W, Real.sqrt (J q) ^ 2 ≤ 2 := by
        rw [Finset.sum_congr rfl fun q _ => Real.sq_sqrt (hJ0 q)]
        exact hJ
      rw [mul_pow, Real.sq_sqrt S0]
      have := mul_le_mul_of_nonneg_right j2 S0
      linarith
    rw [e2]; have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ C0 * m^7 by positivity)
    linarith
  have f3 : M^2 * u / 2 * (p^2 * S) ≤ b := by
    rw [hb, hS, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
    have sn := hsn q hq
    have A := ap q hq; have B := (a'l q hq).1
    have e6 : m^6 * N = M^2 := by rw [hNM]; calc m^6 * M^8 = (m*M)^6 * M^2 := by ring
                                                 _ = _ := by rw [mM]; ring
    calc M^2 * u / 2 * (p^2 * x q^2) = (m^6 * N) * 4 * (u/4) * (a q * (a q / 2)) := by rw [e6, ax]; ring
      _ ≤ (m^6 * N) * 4 * (σ q) * (a q * a' q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left sn (by positivity)) (mul_le_mul_of_nonneg_left B A.le) (by positivity) ?_
          have : 0 ≤ σ q := le_trans (by positivity) sn
          positivity
      _ = _ := by ring
  set c1 := 3 * C0 + 32 with hc1
  have g1' : p^2 * ℓ + 2 * p * (p * (C0 * m^7)) ≤ p^2 * (c1 * m^4) := by
    have : m^7 ≤ m^4 := pow_le_pow_of_le_one m0.le m1 (by norm_num)
    have : C0 * m^7 ≤ C0 * m^4 := mul_le_mul_of_nonneg_left this (by linarith)
    have : p^2 * (ℓ + 2 * (C0 * m^7)) ≤ p^2 * (c1 * m^4) := mul_le_mul_of_nonneg_left (by rw [hℓ, hc1]; linarith) (by positivity)
    linarith
  have g2' : D * ℓ + E2 ≤ p^2 * (10 * c1 * (S * m^4 + m^8 * I + m^7 * Real.sqrt S)) := by
    have r1 := mul_le_mul_of_nonneg_right f1 ℓ0
    have sS := Real.sqrt_nonneg S
    have r2 : 3 * p^2 * S * ℓ ≤ p^2 * (10 * c1 * (S * m^4)) := by
      rw [hℓ]
      have : 3 * (C0 + 32) ≤ 10 * c1 := by rw [hc1]; linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ p^2 * (S * m^4) by positivity)
      linarith
    have r3 : p^2 * (10 * C0 * m^8 * I + 10 * C0 * m^7 * Real.sqrt S) ≤ p^2 * (10 * c1 * (m^8 * I + m^7 * Real.sqrt S)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : C0 ≤ c1 := by rw [hc1]; linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ 10 * (m^8 * I + m^7 * Real.sqrt S) by positivity)
      linarith
    linarith
  have fin : M^16 * u^2 * S^2 ≤ (40 * c1^2) * (I + M * Real.sqrt S + M^4 * S) := by
    have sS := Real.sqrt_nonneg S
    have c0 : 0 < c1 := by rw [hc1]; linarith
    have s1 : (M^2 * u / 2 * (p^2 * S))^2 ≤ p^2 * (c1 * m^4) * (p^2 * (10 * c1 * (S * m^4 + m^8 * I + m^7 * Real.sqrt S))) := by
      refine (pow_le_pow_left₀ (by positivity) f3 2).trans (dc.trans ?_)
      refine mul_le_mul g1' g2' ?_ (by positivity)
      positivity
    have pp : 0 < p^4 * m^12 / 4 := by positivity
    refine le_of_mul_le_mul_left ?_ pp
    have k16 : p^4 * m^12 / 4 * (M^16 * u^2 * S^2) = (M^2 * u / 2 * (p^2 * S))^2 := by
      calc _ = (m*M)^12 * (p^4 / 4 * M^4 * u^2 * S^2) := by ring
        _ = _ := by rw [mM]; ring
    rw [k16]; refine s1.trans (le_of_eq ?_)
    have e1 : m^12 * M^4 = m^8 := by calc _ = (m*M)^4 * m^8 := by ring
                                     _ = _ := by rw [mM]; ring
    have e2 : m^12 * M = m^11 := by calc _ = (m*M) * m^11 := by ring
                                    _ = _ := by rw [mM]; ring
    calc _ = p^4 * (10 * c1^2) * (S * m^8 + m^12 * I + m^11 * Real.sqrt S) := by ring
      _ = p^4 * (10 * c1^2) * (S * (m^12 * M^4) + m^12 * I + (m^12 * M) * Real.sqrt S) := by rw [e1, e2]
      _ = _ := by ring
  have card : I^2 ≤ u^2 * M^8 * S := by
    have c := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ => (1:ℝ)) x
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at c
    have k := hcard
    rw [← hNM]; exact c.trans (mul_le_mul_of_nonneg_right k S0)
  have c40 : 1 ≤ 40 * c1^2 := by have : 1 ≤ c1 := by rw [hc1]; linarith
                                 nlinarith
  have res := wedge_real M1 hu (by linarith) uM I0 S0 c40 card fin
  have e : ∑ q ∈ W, a q = p * I := by rw [hI, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => ax q
  rw [e]; have := mul_le_mul_of_nonneg_left res p0.le; linarith
set_option maxHeartbeats 2000000 in
/-- **one wedge** (Steps 4 and 5) -/
theorem wedge_core {C0 : ℝ} (hC0 : 1 ≤ C0) (hL : 4 ≤ L) {β μ M u s : ℝ} (hM : 0 < M) (hML : M^4 = L) (hβ : Nn L ≤ β) {g : SOp L} (g1 : opN g ≤ 1) (gc : Chg 0 g) (gm : Mom 0 g)
    (hp : ((Nn L)⁻¹)^4 ≤ dG β (Hm L μ) g) (hE : EG β (Hm L μ) g ≤ dG β (Hm L μ) g * (C0 * (M⁻¹)^7)) {J : Site L → ℝ} (hJ0 : ∀ q, 0 ≤ J q) (hJ : ∑ q, J q ≤ 2)
    (hA : ∀ q, EG β (Hm L μ) (bp (bS L) q * g) ≤ dG β (Hm L μ) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q)))
    (hA' : ∀ q, EG β (Hm L μ) ((bp (bS L) q)ᴴ * g) ≤ dG β (Hm L μ) g * (2 * C0 * (M⁻¹)^8 + C0 * (M⁻¹)^7 * Real.sqrt (J q)))
    (hz : ∀ j, ∀ h : ℝ, (h = (M⁻¹)^6 ∨ h = -(M⁻¹)^6) → pf β (two (Hm L μ) - (h:ℂ) • Jj (bS L) j) ≤ Real.exp (β * (C0 * (M⁻¹)^4)) * pf β (two (Hm L μ)))
    (hu : 0 < u) (hu2 : u ≤ 1/2) (hs : s = 1 ∨ s = -1) (j : Bool) (W : Finset (Site L))
    (hW : ∀ q ∈ W, (u/2 < pinf q ∧ pinf q ≤ u) ∧ u/2 < s * pj q j ∧ s * pj q j ≤ u) (thr : ∀ q ∈ W, 4 / Nn L * dG β (Hm L μ) g ≤ dG β (Hm L μ) (bp (bS L) q * g)) :
    ∑ q ∈ W, dG β (Hm L μ) (bp (bS L) q * g) ≤ 3 * (40 * (3 * C0 + 32)^2) * Real.sqrt u * dG β (Hm L μ) g := by
  classical
  have hN := Nn_pos (L := L)
  have hNM : Nn L = M^8 := by unfold Nn; rw [← hML]; ring
  set H := Hm L μ with hH
  set p := dG β H g with hpd
  obtain ⟨a, ha⟩ : ∃ a : Site L → ℝ, a = fun q => dG β H (bp (bS L) q * g) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : Site L → ℝ, a' = fun q => dG β H ((bp (bS L) q)ᴴ * g) := ⟨_, rfl⟩
  have haq : ∀ q, dG β H (bp (bS L) q * g) = a q := fun q => by rw [ha]
  have haq' : ∀ q, dG β H ((bp (bS L) q)ᴴ * g) = a' q := fun q => by rw [ha']
  have a'n : ∀ q, 0 ≤ a' q := fun q => by rw [← haq']; exact dG_nn _
  simp only [haq] at thr ⊢
  set m := M⁻¹ with hm
  have m0 : 0 < m := inv_pos.mpr hM
  have mM : m * M = 1 := inv_mul_cancel₀ hM.ne'
  have L4 : (4:ℝ) ≤ L := by exact_mod_cast hL
  have M1 : 1 ≤ M := by
    by_contra h; push_neg at h
    have : M^4 < 1 := pow_lt_one₀ hM.le h (by norm_num)
    linarith
  have m1 : m ≤ 1 := inv_le_one_of_one_le₀ M1
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have βp : 0 < β := hN.trans_le hβ
  rcases W.eq_empty_or_nonempty with rfl | ⟨q0, hq0⟩
  · rw [Finset.sum_empty]; have := Real.sqrt_nonneg u; positivity
  have uM : 1 ≤ u * M^4 := by
    have := pinf_grid (lt_trans (by positivity) (hW q0 hq0).1.1)
    have h2 := this.trans (hW q0 hq0).1.2
    rw [div_le_iff₀ (by linarith)] at h2
    rw [hML]; linarith [Real.two_le_pi]
  have a4 : ∀ q ∈ W, 4 / Nn L * p ≤ a q := thr
  have ap : ∀ q ∈ W, 0 < a q := fun q hq => lt_of_lt_of_le (by positivity) (a4 q hq)
  have a'l : ∀ q ∈ W, a q / 2 ≤ a' q ∧ a' q ≤ 3 / 2 * a q := fun q hq => by
    have d := abs_le.mp (d_diff (β := β) (μ := μ) (g := g) q)
    rw [← hH, haq, haq', ← hpd] at d
    have t := a4 q hq
    have e : 4 / Nn L * p = 2 * (2 / Nn L * p) := by ring
    rw [e] at t
    exact ⟨by linarith [d.1, d.2], by linarith [d.1, d.2]⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ q ∈ W, 2 * (a q * a' q) := ⟨_, rfl⟩
  set η := fun q => 2 * C0 * m^8 + C0 * m^7 * Real.sqrt (J q) with hη
  have η0 : ∀ q, 0 ≤ η q := fun q => by have := Real.sqrt_nonneg (J q); simp only [hη]; positivity
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = ∑ q ∈ W, 2 * (p * η q * a q + a' q * (p * η q)) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = (C0 + 32) * m^4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = m^6 * ∑ q ∈ W, 4 * Nn L * (s * Real.sin (pj q j)) * (a q * a' q) := ⟨_, rfl⟩
  have dg : ∀ l : ℝ, dG β (two H) (fam (Xg g) (Yg g) (cG W l)) = p^2 + l^2 * D := fun l => by rw [hH, dG_G g gc gm W l, ← hH, hD]; simp only [haq, haq']; rfl
  have D1 : (Nn L)⁻¹^10 ≤ D := by
    have t := a4 q0 hq0; have t' := (a'l q0 hq0).1
    have o : (Nn L)⁻¹^5 ≤ a q0 := by
      refine le_trans ?_ t
      calc (Nn L)⁻¹^5 = (Nn L)⁻¹ * (Nn L)⁻¹^4 := by ring
        _ ≤ (Nn L)⁻¹ * p := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := by rw [div_eq_mul_inv]; nlinarith [mul_pos (inv_pos.mpr hN) p0]
    have o' : (Nn L)⁻¹^5 ≤ 2 * a' q0 := by linarith
    have nn : ∀ r ∈ W, 0 ≤ 2 * (a r * a' r) := fun r hr => by
      have h1 := ap r hr
      have h2 := a'n r
      positivity
    have f := Finset.single_le_sum (f := fun r => 2 * (a r * a' r)) nn hq0
    rw [hD]; refine le_trans ?_ f
    calc (Nn L)⁻¹^10 = (Nn L)⁻¹^5 * (Nn L)⁻¹^5 := by ring
      _ ≤ a q0 * (2 * a' q0) := mul_le_mul o o' (by positivity) (ap q0 hq0).le
      _ = _ := by ring
  have N1 : 1 ≤ Nn L := by rw [hNM]; exact one_le_pow₀ M1
  have p2 : (Nn L)⁻¹^10 ≤ p^2 := by
    calc (Nn L)⁻¹^10 ≤ (Nn L)⁻¹^8 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ N1) (by norm_num)
      _ = ((Nn L)⁻¹^4)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hp 2
  have D0 : 0 ≤ D := le_trans (by positivity) D1
  -- the trial inequality
  have key : ∀ l : ℝ, 0 ≤ (p^2 * ℓ + 2 * p * (p * (C0 * m^7))) - 2 * l * b + l^2 * (D * ℓ + E2) := fun l => by
    have dpos : 0 < dG β (two H) (fam (Xg g) (Yg g) (cG W l)) := by rw [dg]; positivity
    have h' : (-s * m^6 = m^6 ∨ -s * m^6 = -m^6) := by rcases hs with h | h <;> rw [h] <;> simp
    have t := trial (two_he (Hm_h μ)) (Jj_herm (bS L) j) βp dpos (hz j (-s * m^6) h')
    have eg := EG_G (β := β) (μ := μ) g gc gm W l
    have jg := J_G (β := β) (μ := μ) g gc gm W l j
    rw [← hH] at eg jg
    simp only [haq, haq'] at eg jg
    have lg := log_small (N := Nn L) (R := opN (fam (Xg g) (Yg g) (cG W l))) (d := dG β (two H) (fam (Xg g) (Yg g) (cG W l))) (l := l) (β := β) (Lr := L) (by linarith) rfl hβ (opN_nonneg _) (opN_G g g1 W l) (by
      rw [dg]; have := mul_le_mul_of_nonneg_left D1 (sq_nonneg l); linarith)
    have Lm : (L:ℝ)⁻¹ = m^4 := by rw [← hML, hm, inv_pow]
    rw [Lm] at lg
    rw [jg, eg, dg] at t
    rw [dg] at lg
    have q1 : (p^2 + l^2 * D) * (C0 * m^4 + β⁻¹ * Real.log (opN (fam (Xg g) (Yg g) (cG W l))^2 / (p^2 + l^2 * D))) ≤ (p^2 + l^2 * D) * ℓ :=
      mul_le_mul_of_nonneg_left (by rw [hℓ]; linarith) (by positivity)
    have q2 : 2 * (p * EG β H g) ≤ 2 * p * (p * (C0 * m^7)) := by have := mul_le_mul_of_nonneg_left hE p0.le; linarith
    have q3 : ∑ q ∈ W, 2 * (EG β H ((bp (bS L) q)ᴴ * g) * a q + a' q * EG β H (bp (bS L) q * g)) ≤ E2 := by
      rw [hE2]; refine Finset.sum_le_sum fun q hq => ?_
      have r1 := mul_le_mul_of_nonneg_right (hA' q) (ap q hq).le
      have r2 := mul_le_mul_of_nonneg_left (hA q) (a'n q)
      exact mul_le_mul_of_nonneg_left (add_le_add r1 r2) (by norm_num)
    have q4 := mul_le_mul_of_nonneg_left q3 (sq_nonneg l)
    have q5 : -s * m^6 * -(l * ∑ q ∈ W, 8 * Nn L * Real.sin (pj q j) * (a q * a' q)) = 2 * l * b := by
      rw [hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [q5] at t
    linarith
  have hsn : ∀ q ∈ W, u / 4 ≤ s * Real.sin (pj q j) := fun q hq => by
    have e : s * Real.sin (pj q j) = Real.sin (s * pj q j) := by rcases hs with h | h <;> rw [h] <;> simp
    rw [e]
    have h1 := (hW q hq).2
    have x0 : 0 < s * pj q j := by linarith [h1.1]
    have x1 := sin_lb hu (x := s * pj q j) (by rw [abs_of_pos x0]; exact h1.1) (by rw [abs_of_pos x0]; linarith [h1.2])
    rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi x0.le (by linarith [h1.2, Real.two_le_pi]))] at x1
  exact wedge_num W a a' J (fun q => s * Real.sin (pj q j)) hC0 p0 M1 m0 m1 mM hNM hN hu hu2 uM hJ0 ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hJ0 q).trans hJ) ap a'l hsn (shell_card hu W fun q hq => (hW q hq).1) hD hE2 hℓ hb key
end W
end FH.HX.Pm
#print axioms FH.HX.Pm.wedge_core
