/-
FH.HX_XQ: energies of the test operators for an abstract system, inputs `EnB`; port of FH.HX_TV.
-/
import FH.HX_XP
import FH.HX_TW

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3)

section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
variable {β ν : ℝ}
lemma N1 : 1 ≤ Nn L := by
  have : 1 ≤ L := NeZero.pos L
  have : (1:ℝ) ≤ L := by exact_mod_cast this
  unfold Nn; exact one_le_pow₀ this
lemma dG_sn2 (X : Matrix n n ℂ) : dG β (Hs L n) X = sn (rG β (Hs L n)) X ^ 2 := by unfold dG; rw [gib_rG, sn_sq (rG_state (Hs_h (L := L) (n := n)) β)]
lemma EG_ge (hβ : Nn L ≤ β) (U : Matrix n n ℂ) : -(dG β (Hs L n) Uᴴ / Nn L) ≤ EG β (Hs L n) U := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  refine le_trans ?_ (H_2_2_proof _ (Hs L n) U β Hs_h β0).1
  have e1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  exact neg_le_neg (div_le_div_of_nonneg_left (dG_nn _) N0 (hβ.trans (le_mul_of_one_le_left β0.le e1)))
lemma dG_kr (A B : Matrix n n ℂ) : dG β (two (Hs L n)) (A ⊗ₖ B) = dG β (Hs L n) A * dG β (Hs L n) B := by
  have a := gib_re (L := L) (β := β) A; have b := gib_re (L := L) (β := β) B
  rw [gib_rG] at a b
  have k := ex_kr (L := L) (β := β) A B A B
  rw [a, b, ← Complex.ofReal_mul] at k
  show (HI.gib β (two (Hs L n)) ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B))).re = _
  rw [k, Complex.ofReal_re]
/-- energy inputs: double commutators in the Gibbs state, constant `c` -/
structure EnB (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n] (β c : ℝ) : Prop where
  c1 : 1 ≤ c
  b0 : ‖ex (rG β (Hs L n)) (brk (bq n (0 : HI.Site L))ᴴ (brk (Hs L n) (bq n (0 : HI.Site L))))‖ ≤ c / Nn L
  eD : ∀ (D : Matrix n n ℂ) (t : ℝ), D = nq n (0 : HI.Site L) - (t:ℂ) • 1 → |t| ≤ 304 → ‖ex (rG β (Hs L n)) (Dᴴ * brk (bq n (0 : HI.Site L)) (brk (Hs L n) (bq n (0 : HI.Site L))ᴴ) * D)‖ ≤ c / Nn L * (sn (rG β (Hs L n)) D ^ 2 + ((Nn L)⁻¹)^2)
  ap : ∀ p : HI.Site L, ‖ex (rG β (Hs L n)) (brk (nq n p * (bq n (0 : HI.Site L))ᴴ)ᴴ (brk (Hs L n) (nq n p * (bq n (0 : HI.Site L))ᴴ)))‖ ≤ c * (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L
lemma en_num {c EA EB dA dA' dB dB' e N β : ℝ} (c1 : 1 ≤ c) (e0 : 0 ≤ e) (hE : EA ≤ e) (b0 : 0 ≤ dB) (b1 : dB ≤ 1) (b0' : 0 ≤ dB') (b2 : dB' ≤ 1) (hEB : EB ≤ (c + 1) / N) (a0 : 0 ≤ dA) (a0' : 0 ≤ dA') (N0 : 0 < N) (hβ : N ≤ β) :
    EA * dB + dA * EB + (dA * dB + dA' * dB') / β ≤ e + (c + 2) * (dA + dA') / N := by
  have t1 : EA * dB ≤ e := (mul_le_mul_of_nonneg_right hE b0).trans (mul_le_of_le_one_right e0 b1)
  have t2 := mul_le_mul_of_nonneg_left hEB a0
  have t3 : (dA * dB + dA' * dB') / β ≤ (dA + dA') / N :=
    div_le_div₀ (by positivity) (add_le_add (mul_le_of_le_one_right a0 b1) (mul_le_of_le_one_right a0' b2)) N0 hβ
  have t4 : (c + 2) * (dA + dA') / N = dA * ((c + 1) / N) + (dA + dA') / N + (c + 1) * dA' / N := by ring
  have : 0 ≤ (c + 1) * dA' / N := by positivity
  rw [t4]; linarith
set_option maxHeartbeats 1000000 in
/-- energy of a product test operator -/
lemma en_prod {c : ℝ} (eb : EnB L n β c) (hβ : Nn L ≤ β) (A : Matrix n n ℂ) {e : ℝ} (e0 : 0 ≤ e) (hE : EG β (Hs L n) A ≤ e) :
    EG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L)) + (dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L)) + dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L))ᴴ) / β ≤
      e + (c + 2) * (dG β (Hs L n) A + dG β (Hs L n) Aᴴ) / Nn L := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have b1 : dG β (Hs L n) (bq n (0 : HI.Site L)) ≤ 1 := by rw [dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_b (L := L) 0))
  have b2 : dG β (Hs L n) (bq n (0 : HI.Site L))ᴴ ≤ 1 := by rw [dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_bs (L := L) 0))
  have b0 := dG_nn (L := L) (β := β) (bq n (0 : HI.Site L)); have b0' := dG_nn (L := L) (β := β) (bq n (0 : HI.Site L))ᴴ
  have EB : EG β (Hs L n) (bq n (0 : HI.Site L)) ≤ (c + 1) / Nn L := by
    have h1 := (H_2_2_proof _ (Hs L n) (bq n (0 : HI.Site L)) β Hs_h β0).2
    have h2 := congrArg Complex.re h1; rw [Complex.ofReal_re, gib_rG] at h2
    have h3 := (Complex.re_le_norm _).trans eb.b0
    have h4 := EG_ge (L := L) hβ (bq n (0 : HI.Site L))ᴴ
    rw [conjTranspose_conjTranspose] at h4
    have h5 : dG β (Hs L n) (bq n (0 : HI.Site L)) / Nn L ≤ 1 / Nn L := div_le_div_of_nonneg_right b1 N0.le
    have : (c + 1) / Nn L = c / Nn L + 1 / Nn L := by ring
    linarith
  have d1 : dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L)) = dG β (Hs L n) A * dG β (Hs L n) (bq n (0 : HI.Site L)) := dG_kr _ _
  have d2 : dG β (two (Hs L n)) (A ⊗ₖ bq n (0 : HI.Site L))ᴴ = dG β (Hs L n) Aᴴ * dG β (Hs L n) (bq n (0 : HI.Site L))ᴴ := by rw [conjTranspose_kronecker]; exact dG_kr _ _
  have pr := H_2_prod_proof _ (Hs L n) A (bq n (0 : HI.Site L)) β Hs_h β0
  have r := en_num eb.c1 e0 hE b0 b1 b0' b2 EB (dG_nn (L := L) (β := β) A) (dG_nn (L := L) (β := β) Aᴴ) N0 hβ
  rw [← pr, ← d1, ← d2] at r; exact r
/-- shifts of the total charge -/
lemma D_bs (D : Matrix n n ℂ) (t : ℂ) (hD : D = nq n (0 : HI.Site L) - t • 1) : D * (bq n (0 : HI.Site L))ᴴ = (bq n (0 : HI.Site L))ᴴ * D + ((Nn L)⁻¹ : ℂ) • (bq n (0 : HI.Site L))ᴴ := by
  have := nq_bs (L := L) (n := n) 0 0; rw [sub_zero] at this; rw [hD, ← this]; unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
lemma D_b (D : Matrix n n ℂ) (t : ℂ) (hD : D = nq n (0 : HI.Site L) - t • 1) : D * bq n (0 : HI.Site L) = bq n (0 : HI.Site L) * D - ((Nn L)⁻¹ : ℂ) • bq n (0 : HI.Site L) := by
  have := nq_b (L := L) (n := n) 0 0; rw [add_zero] at this
  have k : -(((Nn L)⁻¹ : ℂ) • bq n (0 : HI.Site L)) = brk (nq n (0 : HI.Site L)) (bq n (0 : HI.Site L)) := by rw [this, neg_smul]
  rw [hD, sub_eq_add_neg _ (((Nn L)⁻¹ : ℂ) • bq n (0 : HI.Site L)), k]; unfold brk; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
set_option maxHeartbeats 2000000 in
/-- energy of `B†D` -/
lemma en_D {c : ℝ} (eb : EnB L n β c) (hβ : Nn L ≤ β) (D : Matrix n n ℂ) (t : ℝ) (hD : D = nq n (0 : HI.Site L) - (t:ℂ) • 1) (ht : |t| ≤ 304) :
    EG β (Hs L n) ((bq n (0 : HI.Site L))ᴴ * D) ≤ ((c + 2) * (sn (rG β (Hs L n)) D ^ 2 + ((Nn L)⁻¹)^2)) / Nn L := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hs_h (L := L) (n := n)) β
  set ρ := rG β (Hs L n) with hρ
  set H := Hs L n with hH
  set B : Matrix n n ℂ := bq n (0 : HI.Site L) with hB
  have nH : D * H = H * D := by
    have := chg0.mp (Hs_chg (L := L) (n := n)); rw [hD, nq0]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, this]
  have nρ : D * ρ = ρ * D := rG_comm Hs_h β nH
  have Hρ : H * ρ = ρ * H := rG_comm Hs_h β rfl
  have Dh : Dᴴ = D := by rw [hD, conjTranspose_sub, nqs, neg_zero, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have cy : ∀ X : Matrix n n ℂ, ex ρ (D * X * D) = ex ρ (D * D * X) := fun X => by
    unfold ex; rw [show ρ * (D * X * D) = (ρ * D * X) * D by noncomm_ring, trace_mul_comm, show D * (ρ * D * X) = (D * ρ) * (D * X) by noncomm_ring, nρ]; congr 1; noncomm_ring
  have cH : ∀ X : Matrix n n ℂ, ex ρ (D * D * (X * H)) = ex ρ (D * D * (H * X)) := fun X => by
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
  have b1 : (ex ρ (Dᴴ * brk B (brk H Bᴴ) * D)).re ≤ c / Nn L * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by
    exact (Complex.re_le_norm _).trans (eb.eD D t hD ht)
  have b2 := EG_ge (L := L) hβ (B * D)
  have b3 : dG β H (B * D)ᴴ ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by
    rw [dG_sn2, conjTranspose_mul, Dh, D_bs D t hD, ← hρ]
    have c1 : sn ρ (Bᴴ * D) ≤ sn ρ D := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_bs (L := L) 0))
    have c2 : sn ρ (((Nn L)⁻¹ : ℂ) • Bᴴ) ≤ (Nn L)⁻¹ := by
      rw [sn_smul st, nNi]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs (L := L) 0))
    have c3 := pow_le_pow_left₀ (sn_nn _) ((sn_add st (Bᴴ * D) (((Nn L)⁻¹ : ℂ) • Bᴴ)).trans (add_le_add c1 c2)) 2
    nlinarith [sq_nonneg (sn ρ D - (Nn L)⁻¹)]
  have b4 : dG β H (B * D)ᴴ / Nn L ≤ 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) / Nn L := div_le_div_of_nonneg_right b3 N0.le
  have b5 : EG β H (Bᴴ * D) + EG β H (B * D) ≤ c / Nn L * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) := by rw [e1, e2, ← Complex.add_re, e3]; exact b1
  have : ((c + 2) * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2)) / Nn L = c / Nn L * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) + 2 * (sn ρ D ^ 2 + ((Nn L)⁻¹)^2) / Nn L := by ring
  rw [this]; linarith

/-- the indicator of low `P` -/
def lo : ℝ → ℝ := fun t => if t ≤ 0.005 then 1 else 0
/-- lower bound of `d(B†X)` -/
lemma low_P {ρ : Matrix n n ℂ} (st : IsState ρ) (X : Matrix n n ℂ) : 0.005 * (sn ρ X ^ 2 - sn ρ (gP L n lo * X) ^ 2) - 2 / Nn L * sn ρ X ^ 2 ≤ sn ρ ((bq n (0 : HI.Site L))ᴴ * X) ^ 2 := by
  have N0 := Nn_pos (L := L)
  let h : ℝ → ℝ := fun t => max t 0 - 0.005 * (1 - lo (max t 0))
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    simp only [h, lo]; have := le_max_right t 0; split_ifs with k
    · linarith
    · push_neg at k; linarith
  have eP : gP L n h = Pop (bs L n) - (0.005:ℂ) • (1 - gP L n lo) := by
    have : gP L n h = gP L n fun t => t - 0.005 * (1 - lo t) := by
      rw [gP_fn, gP_fn]; exact fnP_ext (opN_b (L := L) (n := n) 0) fun t t0 _ => by simp only [h]; rw [max_eq_left t0]
    have k : gP L n (fun t => 0.005 * (1 - lo t)) = (0.005:ℂ) • (1 - gP L n lo) := by
      rw [← gP_one (L := L) (n := n), gP_fn (L := L) (fun _ => 1), gP_fn (L := L) lo, fnP_sub, gP_fn]
      unfold fnP; rw [fcal_def (P_he (bq n (0 : HI.Site L))), fcal_def (P_he (bq n (0 : HI.Site L))), ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j; by_cases e : i = j
      · subst e; simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; norm_num
      · simp [e]
    rw [this, ← gP_id (L := L) (n := n), ← k, gP_fn, gP_fn, gP_fn, fnP_sub]
  have pos : 0 ≤ (ex ρ (Xᴴ * gP L n h * X)).re := by
    have e : gP L n h = (gP L n fun t => Real.sqrt (h t))ᴴ * gP L n fun t => Real.sqrt (h t) := by
      rw [gP_fn, gP_fn, fnP_h, fnP_mul]; congr 1; funext t; exact (Real.mul_self_sqrt (h0 t)).symm
    rw [e, show Xᴴ * ((gP L n fun t => Real.sqrt (h t))ᴴ * gP L n fun t => Real.sqrt (h t)) * X = ((gP L n fun t => Real.sqrt (h t)) * X)ᴴ * ((gP L n fun t => Real.sqrt (h t)) * X) by rw [conjTranspose_mul]; noncomm_ring]
    exact ex_sq_nn st _
  have lo2 : gP L n lo = (gP L n lo)ᴴ * gP L n lo := by
    rw [gP_fn, fnP_h, fnP_mul]; congr 1; funext t; unfold lo; split_ifs <;> simp
  have e1 : sn ρ (gP L n lo * X) ^ 2 = (ex ρ (Xᴴ * gP L n lo * X)).re := by
    rw [sn_sq st]; congr 2; nth_rewrite 3 [lo2]; rw [conjTranspose_mul]; noncomm_ring
  have cm : opN (brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ) ≤ 2 / Nn L := by
    have := bp_cm (L := L) (n := n) (0 : HI.Site L); rw [brk_swap]; exact (opN_smul' _ _).trans (by rw [norm_neg, norm_one, one_mul]; exact this)
  have e2 : sn ρ ((bq n (0 : HI.Site L))ᴴ * X) ^ 2 = (ex ρ (Xᴴ * gP L n h * X)).re + 0.005 * (sn ρ X ^ 2 - sn ρ (gP L n lo * X) ^ 2) + (ex ρ (Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X)).re := by
    rw [e1, sn_sq st, sn_sq st, eP]
    have : ((bq n (0 : HI.Site L))ᴴ * X)ᴴ * ((bq n (0 : HI.Site L))ᴴ * X) = Xᴴ * (Pop (bs L n) - (0.005:ℂ) • (1 - gP L n lo)) * X + (0.005:ℂ) • (Xᴴ * X - Xᴴ * gP L n lo * X) + Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X := by
      unfold brk Pop; rw [conjTranspose_mul, conjTranspose_conjTranspose]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub]; noncomm_ring
    rw [this, ex_add', ex_add', ex_smul', ex_sub', Complex.add_re, Complex.add_re, show (0.005:ℂ) = ((0.005:ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.sub_re]
  have b := (Complex.abs_re_le_norm _).trans ((sn_cs3 st X (brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ) X).trans (mul_le_mul_of_nonneg_right cm (mul_nonneg (sn_nn _) (sn_nn _))))
  rw [← pow_two] at b; have := neg_abs_le (ex ρ (Xᴴ * brk (bq n (0 : HI.Site L)) (bq n (0 : HI.Site L))ᴴ * X)).re
  rw [e2]; linarith
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.en_prod
#print axioms FH.HX.Pe.en_D
#print axioms FH.HX.Pe.low_P
