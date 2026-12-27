/-
FH.HX_TV: energies of the test operators and the zero mode (H37) for the pure model: `zero_mode`.
-/
import FH.HX_TU

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section S
variable {L : ℕ} [NeZero L] {β μ ν : ℝ}
lemma N1 : 1 ≤ Nn L := by
  have : 1 ≤ L := NeZero.pos L
  have : (1:ℝ) ≤ L := by exact_mod_cast this
  unfold Nn; exact one_le_pow₀ this
lemma dc_le {μ : ℝ} (hμ : |μ| ≤ 1) {A B : SOp L} (hA : A ∈ NP L) (hB : B ∈ NP L) : opN (brk (Hm L μ) B) ≤ 48 ∧ opN (brk A (brk (Hm L μ) B)) ≤ 48 / Nn L := by
  have N0 := Nn_pos (L := L)
  have h := Hm_Q (L := L) 2 hμ
  have e : brk (Hm L μ) B = -brk B (Hm L μ) := by unfold brk; abel
  have e2 : brk A (-brk B (Hm L μ)) = -brk A (brk B (Hm L μ)) := by unfold brk; noncomm_ring
  have n : ∀ X : SOp L, opN (-X) ≤ opN X := fun X => by have := opN_smul' (-1) X; simpa using this
  constructor
  · rw [e]; refine (n _).trans ((h.2 B hB).op.trans (le_of_eq ?_)); field_simp; norm_num
  · rw [e, e2]; refine (n _).trans (((h.2 B hB).2 A hA).trans (le_of_eq ?_)); field_simp; norm_num
lemma dG_sn2 (X : SOp L) : dG β (Hm L μ) X = sn (rG β (Hm L μ)) X ^ 2 := by unfold dG; rw [gib_rG, sn_sq (rG_state (Hm_h μ) β)]
lemma EG_ge (hβ : Nn L ≤ β) (U : SOp L) : -(dG β (Hm L μ) Uᴴ / Nn L) ≤ EG β (Hm L μ) U := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  refine le_trans ?_ (H_2_2_proof _ (Hm L μ) U β (Hm_h μ) β0).1
  have e1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  exact neg_le_neg (div_le_div_of_nonneg_left (dG_nn _) N0 (hβ.trans (le_mul_of_one_le_left β0.le e1)))
lemma dG_kr (A B : SOp L) : dG β (two (Hm L μ)) (A ⊗ₖ B) = dG β (Hm L μ) A * dG β (Hm L μ) B := by
  have a := gib_re (β := β) (μ := μ) A; have b := gib_re (β := β) (μ := μ) B
  rw [gib_rG] at a b
  have k := ex_kr (β := β) (μ := μ) A B A B
  rw [a, b, ← Complex.ofReal_mul] at k
  show (HI.gib β (two (Hm L μ)) ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B))).re = _
  rw [k, Complex.ofReal_re]
lemma en_num {EA EB dA dA' dB dB' e N β : ℝ} (e0 : 0 ≤ e) (hE : EA ≤ e) (b0 : 0 ≤ dB) (b1 : dB ≤ 1) (b0' : 0 ≤ dB') (b2 : dB' ≤ 1) (hEB : EB ≤ 49 / N) (a0 : 0 ≤ dA) (a0' : 0 ≤ dA') (N0 : 0 < N) (hβ : N ≤ β) :
    EA * dB + dA * EB + (dA * dB + dA' * dB') / β ≤ e + 50 * (dA + dA') / N := by
  have t1 : EA * dB ≤ e := (mul_le_mul_of_nonneg_right hE b0).trans (mul_le_of_le_one_right e0 b1)
  have t2 := mul_le_mul_of_nonneg_left hEB a0
  have t3 : (dA * dB + dA' * dB') / β ≤ (dA + dA') / N :=
    div_le_div₀ (by positivity) (add_le_add (mul_le_of_le_one_right a0 b1) (mul_le_of_le_one_right a0' b2)) N0 hβ
  have t4 : 50 * (dA + dA') / N = dA * (49 / N) + (dA + dA') / N + 49 * dA' / N := by ring
  have : 0 ≤ 49 * dA' / N := by positivity
  rw [t4]; linarith
set_option maxHeartbeats 1000000 in
/-- energy of a product test operator -/
lemma en_prod (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) (A : SOp L) {e : ℝ} (e0 : 0 ≤ e) (hE : EG β (Hm L μ) A ≤ e) :
    EG β (two (Hm L μ)) (A ⊗ₖ bq 0) + (dG β (two (Hm L μ)) (A ⊗ₖ bq 0) + dG β (two (Hm L μ)) (A ⊗ₖ bq 0)ᴴ) / β ≤
      e + 50 * (dG β (Hm L μ) A + dG β (Hm L μ) Aᴴ) / Nn L := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  have b1 : dG β (Hm L μ) (bq 0) ≤ 1 := by rw [dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_b 0))
  have b2 : dG β (Hm L μ) (bq 0)ᴴ ≤ 1 := by rw [dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_bs 0))
  have b0 := dG_nn (β := β) (μ := μ) (bq (0 : HI.Site L)); have b0' := dG_nn (β := β) (μ := μ) (bq (0 : HI.Site L))ᴴ
  have EB : EG β (Hm L μ) (bq 0) ≤ 49 / Nn L := by
    have h1 := (H_2_2_proof _ (Hm L μ) (bq 0) β (Hm_h μ) β0).2
    have h2 := congrArg Complex.re h1; rw [Complex.ofReal_re, gib_rG] at h2
    have h3 := (Complex.re_le_norm _).trans ((ex_le st _).trans (dc_le hμ (bps_NP 0) (bp_NP 0)).2)
    have h4 := EG_ge (μ := μ) hβ (bq (0 : HI.Site L))ᴴ
    rw [conjTranspose_conjTranspose] at h4
    have h5 : dG β (Hm L μ) (bq 0) / Nn L ≤ 1 / Nn L := div_le_div_of_nonneg_right b1 N0.le
    have : (49:ℝ) / Nn L = 48 / Nn L + 1 / Nn L := by ring
    linarith
  have d1 : dG β (two (Hm L μ)) (A ⊗ₖ bq 0) = dG β (Hm L μ) A * dG β (Hm L μ) (bq 0) := dG_kr _ _
  have d2 : dG β (two (Hm L μ)) (A ⊗ₖ bq 0)ᴴ = dG β (Hm L μ) Aᴴ * dG β (Hm L μ) (bq 0)ᴴ := by rw [conjTranspose_kronecker]; exact dG_kr _ _
  have pr := H_2_prod_proof _ (Hm L μ) A (bq 0) β (Hm_h μ) β0
  have r := en_num e0 hE b0 b1 b0' b2 EB (dG_nn (β := β) (μ := μ) A) (dG_nn (β := β) (μ := μ) Aᴴ) N0 hβ
  rw [← pr, ← d1, ← d2] at r; exact r
lemma nq0 : (nq 0 : SOp L) = ((Nn L)⁻¹ : ℂ) • nS L := by
  unfold nq; rw [nS_nx]; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [chi_symm, chi_zero, map_one, one_smul]
/-- shifts of the total charge -/
lemma D_bs (D : SOp L) (t : ℂ) (hD : D = nq 0 - t • 1) : D * (bq 0)ᴴ = (bq 0)ᴴ * D + ((Nn L)⁻¹ : ℂ) • (bq 0)ᴴ := by
  have := nq_bs (L := L) 0 0; rw [sub_zero] at this; rw [hD, ← this]; unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
lemma D_b (D : SOp L) (t : ℂ) (hD : D = nq 0 - t • 1) : D * bq 0 = bq 0 * D - ((Nn L)⁻¹ : ℂ) • bq 0 := by
  have := nq_b (L := L) 0 0; rw [add_zero] at this
  have k : -(((Nn L)⁻¹ : ℂ) • bq (0 : HI.Site L)) = brk (nq 0) (bq 0) := by rw [this, neg_smul]
  rw [hD, sub_eq_add_neg _ (((Nn L)⁻¹ : ℂ) • bq (0 : HI.Site L)), k]; unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
set_option maxHeartbeats 2000000 in
/-- energy of `B†D` -/
lemma en_D (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) (D : SOp L) (t : ℝ) (hD : D = nq 0 - (t:ℂ) • 1) :
    EG β (Hm L μ) ((bq 0)ᴴ * D) ≤ (50 * sn (rG β (Hm L μ)) D ^ 2 + 2 * ((Nn L)⁻¹)^2) / Nn L := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  set ρ := rG β (Hm L μ) with hρ
  set H := Hm L μ with hH
  set B : SOp L := bq 0 with hB
  have nH : D * H = H * D := by
    have := chg0.mp (Hm_chg (L := L) μ); rw [hD, nq0]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have nρ : D * ρ = ρ * D := rG_comm (Hm_h μ) β nH
  have Hρ : H * ρ = ρ * H := rG_comm (Hm_h μ) β rfl
  have Dh : Dᴴ = D := by rw [hD, conjTranspose_sub, nqs, neg_zero, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have cy : ∀ X : SOp L, ex ρ (D * X * D) = ex ρ (D * D * X) := fun X => by
    unfold ex; rw [show ρ * (D * X * D) = (ρ * D * X) * D by noncomm_ring, trace_mul_comm, show D * (ρ * D * X) = (D * ρ) * (D * X) by noncomm_ring, nρ]; congr 1; noncomm_ring
  have cH : ∀ X : SOp L, ex ρ (D * D * (X * H)) = ex ρ (D * D * (H * X)) := fun X => by
    unfold ex; rw [show ρ * (D * D * (X * H)) = (ρ * D * D * X) * H by noncomm_ring, trace_mul_comm, show H * (ρ * D * D * X) = (H * ρ) * D * D * X by noncomm_ring, Hρ]
    congr 1; rw [show ρ * H * D * D * X = ρ * (H * D) * D * X by noncomm_ring, ← nH, show ρ * (D * H) * D * X = ρ * D * (H * D) * X by noncomm_ring, ← nH]; noncomm_ring
  have e1 : EG β H (Bᴴ * D) = (ex ρ (D * D * (B * brk H Bᴴ))).re := by
    unfold EG; rw [gib_rG, ← hρ, ← cy]; congr 2
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Dh]; unfold brk
    rw [show H * (Bᴴ * D) - Bᴴ * D * H = H * Bᴴ * D - Bᴴ * (D * H) by noncomm_ring, nH]; noncomm_ring
  have e2 : EG β H (B * D) = (ex ρ (D * D * (Bᴴ * brk H B))).re := by
    unfold EG; rw [gib_rG, ← hρ, ← cy]; congr 2
    rw [conjTranspose_mul, Dh]; unfold brk
    rw [show H * (B * D) - B * D * H = H * B * D - B * (D * H) by noncomm_ring, nH]; noncomm_ring
  have e3 : ex ρ (D * D * (B * brk H Bᴴ)) + ex ρ (D * D * (Bᴴ * brk H B)) = ex ρ (Dᴴ * brk B (brk H Bᴴ) * D) := by
    rw [Dh, cy]
    have a : ex ρ (D * D * (Bᴴ * brk H B)) = -ex ρ (D * D * (brk H Bᴴ * B)) := by
      have k := cH (Bᴴ * B)
      have s1 : D * D * (Bᴴ * brk H B) = D * D * (Bᴴ * H * B) - D * D * (Bᴴ * B * H) := by unfold brk; noncomm_ring
      have s2 : D * D * (brk H Bᴴ * B) = D * D * (H * (Bᴴ * B)) - D * D * (Bᴴ * H * B) := by unfold brk; noncomm_ring
      rw [s1, s2, ex_sub', ex_sub', k]; ring
    rw [a, ← sub_eq_add_neg, ← ex_sub']; congr 1; unfold brk; noncomm_ring
  have b1 : (ex ρ (Dᴴ * brk B (brk H Bᴴ) * D)).re ≤ 48 / Nn L * sn ρ D ^ 2 := by
    refine (Complex.re_le_norm _).trans ((sn_cs3 st D _ D).trans ?_)
    rw [← pow_two]; exact mul_le_mul_of_nonneg_right (dc_le hμ (bp_NP 0) (bps_NP 0)).2 (sq_nonneg _)
  have b2 := EG_ge (μ := μ) hβ (B * D)
  have b3 : dG β H (B * D)ᴴ ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by
    rw [dG_sn2, conjTranspose_mul, Dh, D_bs D t hD, ← hρ]
    have c1 : sn ρ (Bᴴ * D) ≤ sn ρ D := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_bs 0))
    have c2 : sn ρ (((Nn L)⁻¹ : ℂ) • Bᴴ) ≤ (Nn L)⁻¹ := by
      rw [sn_smul st, nNi]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs 0))
    have c3 := pow_le_pow_left₀ (sn_nn _) ((sn_add st (Bᴴ * D) (((Nn L)⁻¹ : ℂ) • Bᴴ)).trans (add_le_add c1 c2)) 2
    nlinarith [sq_nonneg (sn ρ D - (Nn L)⁻¹)]
  have b4 : dG β H (B * D)ᴴ / Nn L ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) / Nn L := div_le_div_of_nonneg_right b3 N0.le
  have b5 : EG β H (Bᴴ * D) + EG β H (B * D) ≤ 48 / Nn L * sn ρ D ^ 2 := by rw [e1, e2, ← Complex.add_re, e3]; exact b1
  have : (50 * sn ρ D ^ 2 + 2 * ((Nn L)⁻¹)^2) / Nn L = 48 / Nn L * sn ρ D ^ 2 + 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) / Nn L := by ring
  rw [this]; linarith

/-- the indicator of low `P` -/
def lo : ℝ → ℝ := fun t => if t ≤ 0.005 then 1 else 0
/-- lower bound of `d(B†X)` -/
lemma low_P {ρ : SOp L} (st : IsState ρ) (X : SOp L) : 0.005 * (sn ρ X ^ 2 - sn ρ (gP L lo * X) ^ 2) - 2 / Nn L * sn ρ X ^ 2 ≤ sn ρ ((bq 0)ᴴ * X) ^ 2 := by
  have N0 := Nn_pos (L := L)
  let h : ℝ → ℝ := fun t => max t 0 - 0.005 * (1 - lo (max t 0))
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h, lo]; have := le_max_right t 0; split_ifs with k
    · linarith
    · push_neg at k; linarith
  have eP : gP L h = Pop (bS L) - (0.005:ℂ) • (1 - gP L lo) := by
    have : gP L h = gP L fun t => t - 0.005 * (1 - lo t) := by
      rw [gP_fn, gP_fn]; exact fnP_ext (opN_b 0) fun t t0 _ => by simp only [h]; rw [max_eq_left t0]
    have k : gP L (fun t => 0.005 * (1 - lo t)) = (0.005:ℂ) • (1 - gP L lo) := by
      rw [← gP_one, gP_fn (L := L) (fun _ => 1), gP_fn (L := L) lo, fnP_sub, gP_fn]
      unfold fnP; rw [fcal_def (P_he (bq 0)), fcal_def (P_he (bq 0)), ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; by_cases e : i = j
      · subst e; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; norm_num
      · simp [e]
    rw [this, ← gP_id, ← k, gP_fn, gP_fn, gP_fn, fnP_sub]
  have pos : 0 ≤ (ex ρ (Xᴴ * gP L h * X)).re := by
    have e : gP L h = (gP L fun t => Real.sqrt (h t))ᴴ * gP L fun t => Real.sqrt (h t) := by
      rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
    rw [e, show Xᴴ * ((gP L fun t => Real.sqrt (h t))ᴴ * gP L fun t => Real.sqrt (h t)) * X = ((gP L fun t => Real.sqrt (h t)) * X)ᴴ * ((gP L fun t => Real.sqrt (h t)) * X) by rw [conjTranspose_mul]; noncomm_ring]
    exact ex_sq_nn st _
  have lo2 : gP L lo = (gP L lo)ᴴ * gP L lo := by
    rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lo; split_ifs <;> simp
  have e1 : sn ρ (gP L lo * X) ^ 2 = (ex ρ (Xᴴ * gP L lo * X)).re := by
    rw [sn_sq st]; congr 2; nth_rewrite 3 [lo2]; rw [conjTranspose_mul]; noncomm_ring
  have cm : opN (brk (bq (0 : HI.Site L)) (bq 0)ᴴ) ≤ 2 / Nn L := by
    obtain ⟨M, hM, e⟩ := instP.br _ (bp_NP (0 : HI.Site L)) _ (bps_NP 0)
    rw [e]; refine (opN_smul' _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (instP.le _ hM)).trans (le_of_eq (by ring))
  have e2 : sn ρ ((bq 0)ᴴ * X) ^ 2 = (ex ρ (Xᴴ * gP L h * X)).re + 0.005 * (sn ρ X ^ 2 - sn ρ (gP L lo * X) ^ 2) + (ex ρ (Xᴴ * brk (bq 0) (bq 0)ᴴ * X)).re := by
    rw [e1, sn_sq st, sn_sq st, eP]
    have : ((bq 0)ᴴ * X)ᴴ * ((bq 0)ᴴ * X) = Xᴴ * (Pop (bS L) - (0.005:ℂ) • (1 - gP L lo)) * X + (0.005:ℂ) • (Xᴴ * X - Xᴴ * gP L lo * X) + Xᴴ * brk (bq 0) (bq 0)ᴴ * X := by
      unfold brk Pop; rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub]; noncomm_ring
    rw [this, ex_add', ex_add', ex_smul', ex_sub', Complex.add_re, Complex.add_re, show (0.005:ℂ) = ((0.005:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.sub_re]
  have b := (Complex.abs_re_le_norm _).trans ((sn_cs3 st X (brk (bq 0) (bq 0)ᴴ) X).trans (mul_le_mul_of_nonneg_right cm (mul_nonneg (sn_nn _) (sn_nn _))))
  rw [← pow_two] at b; have := neg_abs_le (ex ρ (Xᴴ * brk (bq 0) (bq 0)ᴴ * X)).re
  rw [e2]; linarith
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.low_P
#print axioms FH.HX.Pm.en_D
#print axioms FH.HX.Pm.en_prod
