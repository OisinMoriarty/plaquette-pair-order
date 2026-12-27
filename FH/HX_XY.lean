/-
FH.HX_XY: the energy inputs `EnB` of the abstract Theorem H.16 for the electron model, all `β ≥ N`, uniform in `ε, μ, L`.
-/
import FH.HX_XX
import FH.HX_XJ
import FH.HX_XQ
import FH.HX_XS

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr mul3)

section G
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
lemma ex_sn (st : IsState ρ) (X : Matrix n n ℂ) : ‖ex ρ X‖ ≤ sn ρ X := by
  have := sn_cs st 1 X; rwa [conjTranspose_one, one_mul, sn_one st, one_mul] at this
lemma ex_lk (st : IsState ρ) (A X : Matrix n n ℂ) : ‖ex ρ (A * X)‖ ≤ sn ρ Aᴴ * sn ρ X := by
  have := sn_cs st Aᴴ X; rwa [conjTranspose_conjTranspose] at this
lemma ap_num {c Z u r k : ℝ} (hc : 1 ≤ c) (hZ : 1 ≤ Z) (u0 : 0 ≤ u) (r0 : 0 ≤ r) (k0 : 0 ≤ k) {a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (h1 : a1 ≤ c * u * k * (3 * Z)) (h2 : a2 ≤ c * u * k * Z) (h3 : a3 ≤ c * u * (k * Z)) (h4 : a4 ≤ c * u * (6 * k * Z))
    (h5 : a5 ≤ c * (k * Z) * r) (h6 : a6 ≤ k * (c * k * Z)) (h7 : a7 ≤ r * (c * k * (3 * Z))) (h8 : a8 ≤ r * (c * k * Z)) :
    a1 + a2 + a3 + a4 + (a5 + a6 + a7 + a8) ≤ 11 * c * Z * (u + r + k) * k := by
  have p := mul_nonneg (mul_nonneg (by linarith : 0 ≤ c) (by linarith : 0 ≤ Z)) k0
  have p1 := mul_nonneg p r0; have p2 := mul_nonneg p k0; have p3 := mul_nonneg p u0
  nlinarith
end G

section E
variable {D : Local} (hD : D.Good)
include hD
omit hD in
lemma XV_sm {L : ℕ} [NeZero L] {ε : ℝ} (h : 0 < ε) {ρ : FOp L} (st : IsState ρ) (A B : FOp L) : XV D ε ρ (A + B) ^ 2 ≤ 2 * XV D ε ρ A ^ 2 + 2 * XV D ε ρ B ^ 2 := by
  have k0 := (inv_pos.mpr (Nn_pos (L := L))).le
  rw [XV_sq h, XV_sq h, XV_sq h]
  have : fS D ρ (A + B) ≤ 2 * fS D ρ A + 2 * fS D ρ B := by
    unfold fS; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have := pow_le_pow_left₀ (sn_nn _) (sn_add st (D.qF x * A) (D.qF x * B)) 2; rw [mul_add]
    nlinarith [sq_nonneg (sn ρ (D.qF x * A) - sn ρ (D.qF x * B))]
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ (Nn L)⁻¹ / ε^2 by positivity); linarith
omit hD in
lemma XV_z {L : ℕ} [NeZero L] {ε : ℝ} (h : 0 < ε) {ρ : FOp L} (st : IsState ρ) (z : ℂ) (A : FOp L) : XV D ε ρ (z • A) ^ 2 = ‖z‖^2 * XV D ε ρ A ^ 2 := by
  rw [XV_sq h, XV_sq h]
  have : fS D ρ (z • A) = ‖z‖^2 * fS D ρ A := by
    unfold fS; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [mul_smul_comm, sn_smul st, mul_pow]
  rw [this]; ring
omit hD in
lemma nF'_le {L : ℕ} [NeZero L] (p : HI.Site L) : opN (nF' L p) ≤ 3 := by
  have hN := Nn_pos (L := L)
  unfold nF'; refine (opN_smul' _ _).trans ?_
  rw [nNi, inv_mul_le_iff₀ hN]
  refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => (opN_smul' _ _).trans (show _ ≤ (3:ℝ) by rw [RCLike.norm_conj, chi_n1, one_mul]; exact nF_le x)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_N]
omit hD in
lemma nF'_0 {L : ℕ} [NeZero L] : nF' L 0 = ((Nn L)⁻¹ : ℂ) • Qop L := by
  unfold nF'; rw [Qop_sum]; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul]
/-- failures relative to a function of the charge -/
lemma XV_D : ∃ C ε1 : ℝ, 1 ≤ C ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → 310 ≤ Nn L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β → ∀ t : ℝ, |t| ≤ 305 →
    (Nn L)⁻¹ ≤ sn (rG β (Hmu D L ε μ)) (nF' L 0 - (t:ℂ) • 1) → XV D ε (rG β (Hmu D L ε μ)) (nF' L 0 - (t:ℂ) • 1) ^ 2 ≤ C * sn (rG β (Hmu D L ε μ)) (nF' L 0 - (t:ℂ) • 1) ^ 2 := by
  obtain ⟨C, ε1, hC, h1, h1', H⟩ := fS_E hD
  refine ⟨13 * C, ε1, by linarith, h1, h1', fun ε e0 el L nz hev hL4 hN3 μ hμ β hβ t ht hs => ?_⟩
  have hN := Nn_pos (L := L)
  have k0 : 0 < (Nn L)⁻¹ := inv_pos.mpr hN
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  obtain ⟨W, hW⟩ : ∃ W : FOp L, W = nF' L 0 - (t:ℂ) • 1 := ⟨_, rfl⟩
  rw [← hW] at hs ⊢
  have oW : opN W ≤ 310 := by
    rw [hW]; refine (opN_sub _ _).trans ?_
    have a := opN_smul' (t:ℂ) (1 : FOp L); have b := opN_one (n := Fock L); have c := nF'_le (L := L) 0
    rw [Complex.norm_real, Real.norm_eq_abs] at a
    have := mul_le_mul_of_nonneg_left b (abs_nonneg t); linarith
  have cW : brk (Hmu D L ε μ) W = 0 := by
    have q : Hmu D L ε μ * Qop L = Qop L * Hmu D L ε μ := (Hmu_cons hD L ε μ).commQ L
    rw [hW, nF'_0]; unfold brk; rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, q, mul_one, one_mul, sub_self]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((310:ℝ)⁻¹ : ℝ) := ⟨_, rfl⟩
  have nz' : ‖z‖ = (310:ℝ)⁻¹ := by rw [hz, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have o1 : opN (z • W) ≤ 1 := (opN_smul' _ _).trans (by rw [nz', inv_mul_le_iff₀ (by norm_num)]; linarith)
  have d : dG β (Hmu D L ε μ) (z • W) = (310:ℝ)⁻¹^2 * sn (rG β (Hmu D L ε μ)) W ^ 2 := by
    unfold dG; rw [gib_rG, ← sn_sq st, sn_smul st, nz', mul_pow]
  have ez : EG β (Hmu D L ε μ) (z • W) = 0 := by
    have : brk (Hmu D L ε μ) (z • W) = 0 := by
      have e : brk (Hmu D L ε μ) (z • W) = z • brk (Hmu D L ε μ) W := by unfold brk; rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [e, cW, smul_zero]
    unfold EG; rw [gib_rG, show Hmu D L ε μ * (z • W) - (z • W) * Hmu D L ε μ = 0 from this, mul_zero]; unfold ex; simp
  have low : ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) (z • W) := by
    rw [d, ← mul_pow, show ((Nn L)⁻¹)^4 = ((Nn L)⁻¹ * (Nn L)⁻¹)^2 by ring]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul (inv_anti₀ (by norm_num) hN3) hs k0.le (by norm_num)) 2
  have h := H ε e0 el L nz hev hL4 μ hμ β hβ _ o1 low
  rw [ez, add_zero, d] at h
  have x := XV_z (D := D) e0 st z W
  rw [nz', XV_sq e0 (V := z • W)] at x
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ (Nn L)⁻¹ / ε^2 by positivity)
  rw [x] at h2
  have e : (Nn L)⁻¹ / ε^2 * (C * ε^2 * (13 * Nn L * ((310:ℝ)⁻¹^2 * sn (rG β (Hmu D L ε μ)) W ^ 2))) = (310:ℝ)⁻¹^2 * (13 * C * sn (rG β (Hmu D L ε μ)) W ^ 2) := by field_simp
  rw [e] at h2
  exact le_of_mul_le_mul_left h2 (by norm_num)
set_option maxHeartbeats 2000000 in
/-- **the energy inputs for the electron model** -/
theorem enB : ∃ c ε1 : ℝ, 1 ≤ c ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → 310 ≤ Nn L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β →
    @EnB L _ (Fock L) _ _ _ (sysN hD ε μ) β c := by
  have P1 : Pr (fun _ => (1:ℝ)) (fun _ => 1) 1 := ⟨one_pos, contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
  obtain ⟨C, _, _, e1, hC, -, -, h1, h1', H1⟩ := stepF hD P1
  obtain ⟨c, e2, hc, h2, h2', H2⟩ := brN hD
  obtain ⟨C3, e3, hC3, h3, h3', H3⟩ := XV_D hD
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + 13 * C := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by linarith
  refine ⟨11 * c * Z + c * (100 * (C3 + Z)), min e1 (min e2 e3), by nlinarith, lt_min h1 (lt_min h2 h3), (min_le_left _ _).trans h1', fun ε e0 el L nz hev hL4 hN3 μ hμ β hβ => ?_⟩
  obtain ⟨x1, -⟩ := H1 ε e0 (el.trans (min_le_left _ _)) L nz hev hL4 μ hμ β hβ 1 le_rfl
  have st : IsState (rG β (Hmu D L ε μ)) := rG_state (Hmu_herm D L ε μ) β
  have B := fun V => H2 ε e0 (el.trans ((min_le_right _ _).trans (min_le_left _ _))) L nz hev hL4 μ hμ _ st V
  have X3 := H3 ε e0 (el.trans ((min_le_right _ _).trans (min_le_right _ _))) L nz hev hL4 hN3 μ hμ β hβ
  have hN := Nn_pos (L := L)
  have k0 : 0 < (Nn L)⁻¹ := inv_pos.mpr hN
  letI I := sysN hD (L := L) ε μ
  have ns := fun p => sn_nqs (L := L) (n := Fock L) (ρ := rG β (Hmu D L ε μ)) p
  have nst := fun p => nqs (L := L) (n := Fock L) p
  have ncm := fun p q => nq_comm (L := L) (n := Fock L) p q
  have nbs := fun p => nq_bs (L := L) (n := Fock L) p 0
  have nb := fun p => nq_b (L := L) (n := Fock L) p 0
  change ∀ p, sn (rG β (Hmu D L ε μ)) (nF' L p)ᴴ = sn (rG β (Hmu D L ε μ)) (nF' L p) at ns
  change ∀ p, (nF' L p)ᴴ = nF' L (-p) at nst
  change ∀ p q, nF' L p * nF' L q = nF' L q * nF' L p at ncm
  change ∀ p, brk (nF' L p) (bp D.bF 0)ᴴ = ((Nn L)⁻¹ : ℂ) • (bp D.bF (0 - p))ᴴ at nbs
  change ∀ p, brk (nF' L p) (bp D.bF 0) = (-((Nn L)⁻¹ : ℂ)) • bp D.bF (0 + p) at nb
  set H := Hmu D L ε μ with hH
  set ρ := rG β H with hρ
  set b : FOp L := bp D.bF 0 with hb
  have zs : ∀ {A : FOp L} {a : ℝ}, Cm D A → opN A ≤ a → Zs D ε ρ A ≤ a * Z := fun {A a} hA ha => by
    have x := XV_le hD e0 st hA ha (1 : FOp L); rw [mul_one] at x
    have s := (sn_le st A).trans ha
    have a0 := (opN_nonneg A).trans ha
    have := mul_le_mul_of_nonneg_left x1 a0
    show sn ρ A + XV D ε ρ A ≤ _; rw [hZ]; linarith
  have z1 : Zs D ε ρ 1 ≤ 1 * Z := zs Cm.one opN_one
  have cb := cm_b hD (L := L) 0
  have ob : ∀ p : HI.Site L, opN (bp D.bF p : FOp L) ≤ 1 := fun p => (inst hD (L := L)).le _ (bq_NS hD p).1
  have obs : ∀ p : HI.Site L, opN (bp D.bF p : FOp L)ᴴ ≤ 1 := fun p => (inst hD (L := L)).le _ (bq_NS hD p).2
  have nk : ‖((Nn L)⁻¹ : ℂ)‖ = (Nn L)⁻¹ := nNi
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · show ‖ex ρ (brk bᴴ (brk H b))‖ ≤ _
    have h := (B 1).2.2.1; rw [mul_one] at h
    refine (ex_sn st _).trans (h.trans ?_)
    rw [div_eq_mul_inv]
    have := mul_le_mul_of_nonneg_left z1 (show 0 ≤ c * (Nn L)⁻¹ by positivity)
    have t : 0 ≤ (10 * c * Z + c * (100 * (C3 + Z))) * (Nn L)⁻¹ := by positivity
    linarith
  · intro W t hW ht
    change W = nF' L 0 - (t:ℂ) • 1 at hW
    show ‖ex ρ (Wᴴ * brk b (brk H bᴴ) * W)‖ ≤ _ * (sn ρ W ^ 2 + _)
    have s0 := sn_nn (ρ := ρ) W
    have xW : XV D ε ρ W ^ 2 ≤ (18 * C3 + 8 * Z^2) * (sn ρ W + (Nn L)⁻¹)^2 := by
      by_cases c1 : (Nn L)⁻¹ ≤ sn ρ W
      · rw [hW] at c1 ⊢
        refine (X3 t (by linarith) c1).trans ?_
        have : sn ρ (nF' L 0 - (t:ℂ) • 1) ^ 2 ≤ (sn ρ (nF' L 0 - (t:ℂ) • 1) + (Nn L)⁻¹) ^ 2 := pow_le_pow_left₀ (sn_nn _) (by linarith) 2
        exact mul_le_mul (by nlinarith [sq_nonneg Z]) this (sq_nonneg _) (by positivity)
      · push_neg at c1
        obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = t - 2 * (Nn L)⁻¹ := ⟨_, rfl⟩
        obtain ⟨W', hW'⟩ : ∃ W' : FOp L, W' = nF' L 0 - (t':ℂ) • 1 := ⟨_, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r : ℂ, r = ((2 * (Nn L)⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
        have nr : ‖r‖ = 2 * (Nn L)⁻¹ := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have e : W' = W + r • 1 := by rw [hW', hW, ht', hr]; push_cast; module
        have e' : W = W' + (-r) • 1 := by rw [e]; module
        have sr : sn ρ (r • 1) = 2 * (Nn L)⁻¹ := by rw [sn_smul st, sn_one st, mul_one, nr]
        have u : sn ρ W' ≤ 3 * (Nn L)⁻¹ := by have := sn_add st W (r • 1); rw [← e, sr] at this; linarith
        have l : (Nn L)⁻¹ ≤ sn ρ W' := by
          have e2 : r • (1 : FOp L) = W' - W := by rw [e]; abel
          have := sn_sub st W' W; rw [← e2, sr] at this; linarith
        have k3 : (Nn L)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
        have x' := X3 t' (by rw [ht']; rw [abs_le] at ht ⊢; constructor <;> linarith [ht.1, ht.2]) (by rw [← hW']; exact l)
        rw [← hW'] at x'
        have y := XV_sm (D := D) e0 st W' ((-r) • 1)
        rw [← e', XV_z e0 st, norm_neg, nr] at y
        have x1' : XV D ε ρ 1 ^ 2 ≤ Z^2 := pow_le_pow_left₀ (XV_nn e0 _ _) (by rw [hZ]; linarith) 2
        have u2 := pow_le_pow_left₀ (sn_nn _) u 2
        have v1 := mul_le_mul_of_nonneg_left u2 (by linarith : (0:ℝ) ≤ C3)
        have v2 := mul_le_mul_of_nonneg_left x1' (sq_nonneg (2 * (Nn L)⁻¹))
        have v3 : (Nn L)⁻¹ ^ 2 ≤ (sn ρ W + (Nn L)⁻¹) ^ 2 := pow_le_pow_left₀ k0.le (by linarith) 2
        have v4 := mul_le_mul_of_nonneg_left v3 (show 0 ≤ 18 * C3 + 8 * Z^2 by positivity)
        nlinarith
    have xW' : XV D ε ρ W ≤ (18 * C3 + 8 * Z) * (sn ρ W + (Nn L)⁻¹) := by
      refine le_of_sq_le_sq (xW.trans ?_) (by positivity)
      rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _); nlinarith
    have h := (B W).2.1
    have g : ‖ex ρ (Wᴴ * (brk b (brk H bᴴ) * W))‖ ≤ sn ρ W * (c * (Nn L)⁻¹ * Zs D ε ρ W) := (sn_cs st W _).trans (mul_le_mul_of_nonneg_left h s0)
    rw [mul_assoc]; refine g.trans ?_
    have zW : Zs D ε ρ W ≤ (19 * C3 + 8 * Z) * (sn ρ W + (Nn L)⁻¹) := by
      show sn ρ W + XV D ε ρ W ≤ _; nlinarith [mul_nonneg (by linarith : 0 ≤ C3 - 1) (add_nonneg s0 k0.le)]
    have w1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zW (show 0 ≤ c * (Nn L)⁻¹ by positivity)) s0
    have w2 : sn ρ W * (sn ρ W + (Nn L)⁻¹) ≤ 2 * (sn ρ W ^ 2 + ((Nn L)⁻¹)^2) := by nlinarith [sq_nonneg (sn ρ W - (Nn L)⁻¹)]
    have w3 := mul_le_mul_of_nonneg_left w2 (show 0 ≤ c * (Nn L)⁻¹ * (19 * C3 + 8 * Z) by positivity)
    have w4 : 0 ≤ (11 * c * Z + c * (62 * C3 + 84 * Z)) * (Nn L)⁻¹ * (sn ρ W ^ 2 + ((Nn L)⁻¹)^2) := by positivity
    rw [div_eq_mul_inv]; linarith
  · intro p
    show ‖ex ρ (brk (nF' L p * bᴴ)ᴴ (brk H (nF' L p * bᴴ)))‖ ≤ _ * (pinf p + sn ρ (nF' L p) + _) / _
    have p0 : 0 ≤ pinf p := (abs_nonneg _).trans (le_max_left _ _)
    have r0 := sn_nn (ρ := ρ) (nF' L p)
    rw [conjTranspose_mul, conjTranspose_conjTranspose, FH.HX.Pm.dc_alg _ _ _ _ _ (by rw [nst]; exact ncm _ _)]
    have cn := cm_n hD (L := L) p; have cn' := cm_n hD (L := L) (-p)
    have on := nF'_le (L := L) p; have on' := nF'_le (L := L) (-p)
    have cu : 0 ≤ c * pinf p := by positivity
    have cuk : 0 ≤ c * pinf p * (Nn L)⁻¹ := by positivity
    have ck : 0 ≤ c * (Nn L)⁻¹ := by positivity
    have nn : sn ρ (nF' L p)ᴴ = sn ρ (nF' L p) := ns p
    have n1 : brk (nF' L (-p)) bᴴ = ((Nn L)⁻¹ : ℂ) • (bp D.bF (0 - -p))ᴴ := nbs (-p)
    have n2 : brk b (nF' L p) = ((Nn L)⁻¹ : ℂ) • bp D.bF (0 + p) := by
      have := nb p; rw [neg_smul] at this; rw [show brk b (nF' L p) = -brk (nF' L p) b by unfold brk; abel, this, neg_neg]
    rw [← nst] at n1 cn' on'
    have t1 : ‖ex ρ (brk b (brk (nF' L p) H) * ((nF' L p)ᴴ * bᴴ))‖ ≤ c * pinf p * (Nn L)⁻¹ * (3 * Z) :=
      (ex_sn st _).trans (((B _).2.2.2.2 p).2.1.trans (mul_le_mul_of_nonneg_left (zs (cn'.mul cb.2) ((mul3 on' (obs 0)).trans (by norm_num))) cuk))
    have t2 : ‖ex ρ (b * brk (nF' L p)ᴴ (brk (nF' L p) H) * bᴴ)‖ ≤ c * pinf p * (Nn L)⁻¹ * Z := by
      rw [mul_assoc]; refine (ex_lk st _ _).trans ?_
      have a := ((B bᴴ).2.2.2.2 p).2.2 (-p); rw [← nst] at a
      have a2 := a.trans (mul_le_mul_of_nonneg_left (zs cb.2 (obs 0)) cuk); rw [one_mul] at a2
      exact (mul_le_of_le_one_left (sn_nn _) ((sn_le st _).trans (obs 0))).trans a2
    have t3 : ‖ex ρ (brk (nF' L p) H * (b * brk (nF' L p)ᴴ bᴴ))‖ ≤ c * pinf p * ((Nn L)⁻¹ * Z) := by
      refine (ex_sn st _).trans (((B _).2.2.2.2 p).1.trans (mul_le_mul_of_nonneg_left (zs (cb.1.mul ?_) ?_) cu))
      · rw [n1]; exact (cm_b hD _).2.smul _
      · refine (mul3 (ob 0) (b := (Nn L)⁻¹) ?_).trans (le_of_eq (one_mul _))
        rw [n1]; exact (opN_smul' _ _).trans (by rw [nk]; exact mul_le_of_le_one_right k0.le (obs _))
    have t4 : ‖ex ρ (brk (nF' L p) H * (brk b bᴴ * (nF' L p)ᴴ))‖ ≤ c * pinf p * (6 * (Nn L)⁻¹ * Z) := by
      have q := (((inst hD (L := L)).m 1 (bq_NS hD 0).2).2 _ (bq_NS hD 0).1).op; rw [pow_one] at q
      refine (ex_sn st _).trans (((B _).2.2.2.2 p).1.trans (mul_le_mul_of_nonneg_left (zs (Cm.mul ?_ cn') ?_) cu))
      · exact (cb.1.mul cb.2).sub (cb.2.mul cb.1)
      · refine (mul3 q on').trans (le_of_eq (by ring))
    have t5 : ‖ex ρ (brk b (nF' L p) * brk H bᴴ * (nF' L p)ᴴ)‖ ≤ c * ((Nn L)⁻¹ * Z) * sn ρ (nF' L p) := by
      refine (ex_lk st _ _).trans ?_
      rw [nn, conjTranspose_mul, FH.HX.Pm.brk_star, conjTranspose_conjTranspose, show Hᴴ = H from Hmu_herm D L ε μ]
      refine mul_le_mul_of_nonneg_right ?_ r0
      rw [show brk b H = -brk H b by unfold brk; abel, neg_mul, sn_neg st]
      refine (B _).1.trans (mul_le_mul_of_nonneg_left (zs ?_ ?_) (by linarith))
      · rw [n2, conjTranspose_smul]; exact (cm_b hD _).2.smul _
      · rw [n2]; exact (opN_star_le _).trans ((opN_smul' _ _).trans (by rw [nk]; exact mul_le_of_le_one_right k0.le (ob _)))
    have c8 : sn ρ (brk (nF' L p)ᴴ (brk H bᴴ)) ≤ c * (Nn L)⁻¹ * Z := by
      have a := (B 1).2.2.2.1 (-p); rw [← nst, mul_one] at a
      have := mul_le_mul_of_nonneg_left z1 ck; rw [one_mul] at this; exact a.trans this
    have t6 : ‖ex ρ (brk b (nF' L p) * brk (nF' L p)ᴴ (brk H bᴴ))‖ ≤ (Nn L)⁻¹ * (c * (Nn L)⁻¹ * Z) := by
      refine (ex_lk st _ _).trans (mul_le_mul ?_ c8 (sn_nn _) k0.le)
      rw [n2]; exact (sn_le st _).trans ((opN_star_le _).trans ((opN_smul' _ _).trans (by rw [nk]; exact mul_le_of_le_one_right k0.le (ob _))))
    have t7 : ‖ex ρ (nF' L p * brk b (brk H bᴴ) * (nF' L p)ᴴ)‖ ≤ sn ρ (nF' L p) * (c * (Nn L)⁻¹ * (3 * Z)) := by
      rw [mul_assoc]; refine (ex_lk st _ _).trans ?_
      rw [nn]; exact mul_le_mul_of_nonneg_left ((B _).2.1.trans (mul_le_mul_of_nonneg_left (zs cn' on') ck)) r0
    have t8 : ‖ex ρ (nF' L p * (b * brk (nF' L p)ᴴ (brk H bᴴ)) * 1)‖ ≤ sn ρ (nF' L p) * (c * (Nn L)⁻¹ * Z) := by
      rw [mul_one]; refine (ex_lk st _ _).trans ?_
      rw [nn]; exact mul_le_mul_of_nonneg_left ((sn_mul st _ _).trans ((mul_le_of_le_one_left (sn_nn _) (ob 0)).trans c8)) r0
    have ng : ∀ X : FOp L, ex ρ (-X) = -ex ρ X := fun X => by have := ex_smul' ρ (-1) X; simpa using this
    have A := ap_num hc Z1 p0 r0 k0.le t1 t2 t3 t4 t5 t6 t7 t8
    simp only [ex_add', ng]
    have tri : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℂ, ‖-(x1 + x2 + x3 + x4) + (x5 + x6 + x7 + x8)‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + (‖x5‖ + ‖x6‖ + ‖x7‖ + ‖x8‖) := fun x1 x2 x3 x4 x5 x6 x7 x8 => by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    refine (tri _ _ _ _ _ _ _ _).trans (A.trans ?_)
    rw [div_eq_mul_inv, one_div]
    have : 0 ≤ c * (100 * (C3 + Z)) * (pinf p + sn ρ (nF' L p) + (Nn L)⁻¹) * (Nn L)⁻¹ := mul_nonneg (mul_nonneg (by positivity) (add_nonneg (add_nonneg p0 r0) k0.le)) k0.le
    linarith
end E
end FH.HX.Pe
#print axioms FH.HX.Pe.enB
