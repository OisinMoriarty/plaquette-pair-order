/-
FH.HX_TY: the estimate of one nonzero mode of Theorem H.16 for the pure model: `one_mode`, and the passage from `A_p` to `n_p`, `rp_le` ((H43)).
-/
import FH.HX_TX

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

lemma om_num {N T a y Z C g E u r θ : ℝ} (hN : 1 ≤ N) (ha : 0.02 ≤ a) (y0 : 0 ≤ y) (Z0 : 0 ≤ Z) (T0 : 0 ≤ T) (hC : 1 ≤ C) (g0 : 0 ≤ g) (u0 : 0 ≤ u) (r0 : 0 ≤ r) (hθ : 0 < θ)
    (h1 : N * T^2 ≤ 4000000 * C^2 * (1 + g) * E) (h2 : E ≤ 400 * (u + r + 1/N) / N) (h3 : a * y^2 ≤ T + y * Z) :
    y^2 ≤ 2000000 * C / N * (θ * (1 + g) + (u + r + 1/N) / θ) + 2500 * Z^2 := by
  have N0 : 0 < N := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = u + r + 1/N := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  rw [← hs] at h2 ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = θ * (1 + g) + s / θ := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  rw [← hM]
  have gs : 4 * ((1 + g) * s) ≤ M^2 := by
    have : (1 + g) * s = (θ * (1 + g)) * (s / θ) := by field_simp
    rw [this, hM]; nlinarith [sq_nonneg (θ * (1 + g) - s / θ)]
  have t1 : T ≤ 20000 * C / N * M := by
    have e : (N * T)^2 ≤ (20000 * C * M)^2 := by
      have k := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) N0.le
      have e1 : N * (4000000 * C^2 * (1 + g) * (400 * s / N)) = 1600000000 * C^2 * ((1 + g) * s) := by field_simp; ring
      rw [e1] at k
      have k2 := mul_le_mul_of_nonneg_left gs (show 0 ≤ 400000000 * C^2 by positivity)
      calc (N * T)^2 = N * (N * T^2) := by ring
        _ ≤ 1600000000 * C^2 * ((1 + g) * s) := k
        _ = 400000000 * C^2 * (4 * ((1 + g) * s)) := by ring
        _ ≤ 400000000 * C^2 * M^2 := k2
        _ = _ := by ring
    have := abs_le_of_sq_le_sq' e (by positivity) |>.2
    rw [div_mul_eq_mul_div, le_div_iff₀ N0]; linarith
  have a1 : 0.02 * y^2 ≤ a * y^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
  have a2 : y * Z ≤ 0.01 * y^2 + 25 * Z^2 := by nlinarith [sq_nonneg (0.1 * y - 5 * Z)]
  have : 2000000 * C / N * M = 100 * (20000 * C / N * M) := by ring
  rw [this]; linarith

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
/-- (H41) -/
lemma en_Ap (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) (p : HI.Site L) :
    EG β (two (Hm L μ)) (Ap p ⊗ₖ bq 0) + (dG β (two (Hm L μ)) (Ap p ⊗ₖ bq 0) + dG β (two (Hm L μ)) (Ap p ⊗ₖ bq 0)ᴴ) / β ≤ 400 * (pinf p + sn (rG β (Hm L μ)) (nq p) + 1 / Nn L) / Nn L := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  have r0 := sn_nn (ρ := rG β (Hm L μ)) (nq p)
  have r1 : sn (rG β (Hm L μ)) (nq p) ≤ 1 := (sn_le st _).trans (instP.le _ (nq_NP p))
  have P0 := pinf0 p
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0, one_mul]; exact N1
  have i0 : 0 < 1 / Nn L := by positivity
  have d1 : dG β (Hm L μ) (Ap p) ≤ 3 * sn (rG β (Hm L μ)) (nq p) + 1 / Nn L := by
    have e : (Ap p : SOp L) = (bq 0)ᴴ * nq p + ((Nn L)⁻¹ : ℂ) • (bq (-p))ᴴ := by
      have := nq_bs (L := L) p 0; rw [zero_sub] at this; rw [← this]; unfold Ap brk; abel
    have k : sn (rG β (Hm L μ)) (Ap p) ≤ sn (rG β (Hm L μ)) (nq p) + 1 / Nn L := by
      rw [e]; refine (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left r0 (opN_bs 0))) ?_)
      rw [sn_smul st, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs _))
    rw [dG_sn2]; have := pow_le_pow_left₀ (sn_nn _) k 2; nlinarith
  have d2 : dG β (Hm L μ) (Ap p)ᴴ ≤ sn (rG β (Hm L μ)) (nq p) := by
    rw [dG_sn2]; unfold Ap; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have k : sn (rG β (Hm L μ)) (bq 0 * (nq p)ᴴ) ≤ sn (rG β (Hm L μ)) (nq p) := by
      rw [← sn_nqs p]; exact (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b 0))
    have := pow_le_pow_left₀ (sn_nn _) k 2; nlinarith
  have E1 : EG β (Hm L μ) (Ap p) ≤ (48 * pinf p + 195 * sn (rG β (Hm L μ)) (nq p) + 97 * (1 / Nn L)) / Nn L := by
    have h1 := (H_2_2_proof _ (Hm L μ) (Ap p) β (Hm_h μ) β0).2
    have h2 := congrArg Complex.re h1; rw [Complex.ofReal_re, gib_rG] at h2
    have h3 := (Complex.re_le_norm _).trans (dc_Ap hμ st p)
    have h4 := EG_ge (μ := μ) hβ (Ap p : SOp L)ᴴ
    rw [conjTranspose_conjTranspose] at h4
    have h5 : dG β (Hm L μ) (Ap p) / Nn L ≤ (3 * sn (rG β (Hm L μ)) (nq p) + 1 / Nn L) / Nn L := div_le_div_of_nonneg_right d1 N0.le
    have : (48 * pinf p + 195 * sn (rG β (Hm L μ)) (nq p) + 97 * (1 / Nn L)) / Nn L = (48 * pinf p + 192 * sn (rG β (Hm L μ)) (nq p) + 96 / Nn L) / Nn L + (3 * sn (rG β (Hm L μ)) (nq p) + 1 / Nn L) / Nn L := by ring
    rw [this]; linarith
  refine (en_prod hμ hβ (Ap p) (by positivity) E1).trans ?_
  rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) N0.le

/-- remainder -/
def Rem (lm : HI.Site L → ℝ) (p : HI.Site L) : SOp L := ∑ q, (if q = 0 then 0 else (lm q : ℂ)) • (nq (p + q) * (bq q)ᴴ)
/-- `N⁻¹∑λ + ∑λ|ĉ|` -/
def Sp (ρ : SOp L) (lm : HI.Site L → ℝ) (p : HI.Site L) : ℝ := ∑ q, lm q * ((sn ρ (nq (p + q)) + 1 / Nn L) * sn ρ (bq (-(p + q))) + 1 / Nn L)
set_option maxHeartbeats 1000000 in
/-- **one mode** -/
theorem one_mode (hμ : |μ| ≤ 1) (hβ : Nn L ≤ β) {ν : ℝ} {lm : HI.Site L → ℝ} {Cf : ℝ} (l0 : lm 0 = 1) (l1 : ∀ q, 0 ≤ lm q) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (hC : 1 ≤ Cf)
    (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖mk lm j q‖ ≤ Cf) (ha : 0.02 ≤ (HI.gib β (Hm L μ) (Pop (bS L))).re) (p : HI.Site L) (hp : ∀ q, lm q ≠ 0 → p + q ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    sn (rG β (Hm L μ)) (Ap p) ^ 2 ≤ 2000000 * Cf / Nn L * (θ * (1 + gp (rG β (Hm L μ)) ν lm p) + (pinf p + sn (rG β (Hm L μ)) (nq p) + 1 / Nn L) / θ)
      + 2500 * (sn (rG β (Hm L μ)) (Rem lm p) + Sp (rG β (Hm L μ)) lm p * sn (rG β (Hm L μ)) (bq (-p))ᴴ) ^ 2 := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hm_h (L := L) μ) β
  have aC := aP_re (L := L) β μ
  have F := field_ineq (ν := ν) β0 l0 hk hC h ha p (A := Ap p) (by unfold Ap; have := (nq_chg p).mul (bp_chg (0 : HI.Site L)).star; simpa using this)
  have E1 := en_Ap hμ hβ p
  set ρ := rG β (Hm L μ) with hρ
  set a : ℝ := (HI.gib β (Hm L μ) (Pop (bS L))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have a1 : a ≤ 1 := by
    have : a = dG β (Hm L μ) (bq 0) := rfl
    rw [this, dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_b 0))
  set A : SOp L := Ap p with hA
  have w0 := sn_nn (ρ := ρ) (bq (-p))ᴴ
  have y0 := sn_nn (ρ := ρ) A
  have S0 : 0 ≤ Sp ρ lm p := Finset.sum_nonneg fun q _ => mul_nonneg (l1 q) (add_nonneg (mul_nonneg (add_nonneg (sn_nn _) (by positivity)) (sn_nn _)) (by positivity))
  refine om_num N1 ha y0 (add_nonneg (sn_nn _) (mul_nonneg S0 w0)) (norm_nonneg _) hC (gp_nn _ _ _ _) (pinf0 p) (sn_nn _) hθ F E1 ?_
  -- the identity
  have half : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have s1 : ∀ q, sy (nq (p + q)) (bq q)ᴴ = nq (p + q) * (bq q)ᴴ - ((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • (bq (-p))ᴴ := fun q => by
    have := nq_bs (L := L) (p + q) q; rw [show q - (p + q) = -p by abel] at this
    rw [← smul_smul, ← this]; unfold sy brk; module
  have s2 : ∀ k : HI.Site L, sy (nq k) (bq (-k)) = nq k * bq (-k) + ((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • bq 0 := fun k => by
    have := nq_b (L := L) k (-k); rw [neg_add_cancel] at this
    have e : (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • bq (0 : HI.Site L)) = -((1/2:ℂ) • brk (nq k) (bq (-k))) := by rw [this]; module
    rw [e]; unfold sy brk; module
  have cb : ∀ k : HI.Site L, ‖ex ρ ((bq 0)ᴴ * sy (nq k) (bq (-k)))‖ ≤ (sn ρ (nq k) + 1 / Nn L) * sn ρ (bq (-k)) + (1/2) * (1 / Nn L) := fun k => by
    rw [s2, mul_add, ex_add', mul_smul_comm, ex_smul']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have e : (bq 0)ᴴ * (nq k * bq (-k)) = ((nq k)ᴴ * bq 0)ᴴ * bq (-k) := by rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
      rw [e]; refine (sn_cs st _ _).trans (mul_le_mul_of_nonneg_right ?_ (sn_nn _))
      have f : (nq k : SOp L)ᴴ * bq 0 = bq 0 * (nq k)ᴴ + (-((Nn L)⁻¹ : ℂ)) • bq (-k) := by
        have := nq_b (L := L) (-k) 0; rw [zero_add] at this; rw [← this, nqs]; unfold brk; abel
      rw [f]; refine (sn_add st _ _).trans (add_le_add ?_ ?_)
      · rw [← sn_nqs k]; exact (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b 0))
      · rw [sn_smul st, norm_neg, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_b _))
    · rw [norm_mul, norm_mul, half, nNi, one_div (Nn L)]
      have : ‖ex ρ ((bq (0 : HI.Site L))ᴴ * bq 0)‖ ≤ 1 := (ex_le st _).trans ((opN_mul _ _).trans (mul_le_one₀ (opN_bs 0) (opN_nonneg _) (opN_b 0)))
      exact mul_le_of_le_one_right (show (0:ℝ) ≤ 1/2 * (Nn L)⁻¹ by positivity) this
  set t : ℂ := ex ρ (Aᴴ * (bq (-p))ᴴ) with ht
  have tn : ‖t‖ ≤ sn ρ A * sn ρ (bq (-p))ᴴ := sn_cs st _ _
  have T1 : Tn ρ ν lm p A = (a:ℂ) * (ex ρ (Aᴴ * A) + ex ρ (Aᴴ * Rem lm p)) - ∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq 0)ᴴ * sy (nq (p + q)) (bq (-(p + q))))) * t := by
    have e1 : ∀ q, (lm q : ℂ) * (aP ρ * ex ρ (Aᴴ * sy (nt ν (p + q)) (bq q)ᴴ) - ex ρ ((bq 0)ᴴ * sy (nt ν (p + q)) (bq (-(p + q)))) * ex ρ (Aᴴ * (bq (-p))ᴴ)) =
        (a:ℂ) * ((lm q : ℂ) * ex ρ (Aᴴ * (nq (p + q) * (bq q)ᴴ))) - (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq 0)ᴴ * sy (nq (p + q)) (bq (-(p + q))))) * t := fun q => by
      by_cases z : lm q = 0
      · rw [z]; push_cast; ring
      · rw [nt_ne (hp q z), s1, mul_sub Aᴴ, ex_sub', mul_smul_comm, ex_smul', ← ht, aC]; ring
    have e2 : ∑ q, (lm q : ℂ) * ex ρ (Aᴴ * (nq (p + q) * (bq q)ᴴ)) = ex ρ (Aᴴ * A) + ex ρ (Aᴴ * Rem lm p) := by
      unfold Rem; rw [Finset.mul_sum, ex_sum', ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ← Finset.add_sum_erase _ (fun q => ex ρ (Aᴴ * (if q = 0 then 0 else (lm q : ℂ)) • (nq (p + q) * (bq q)ᴴ))) (Finset.mem_univ (0 : HI.Site L))]
      rw [if_pos rfl, zero_smul, mul_zero, l0, add_zero]
      have z : ex ρ (0 : SOp L) = 0 := by unfold ex; rw [mul_zero, trace_zero]
      rw [z, zero_add]; push_cast; rw [one_mul]; congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [if_neg (Finset.ne_of_mem_erase hq), mul_smul_comm, ex_smul']
    unfold Tn; simp only [e1]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e2]
  have dA : ex ρ (Aᴴ * A) = ((sn ρ A ^ 2 : ℝ):ℂ) := by
    rw [sn_sq st]; have := gib_re (β := β) (μ := μ) A; rw [gib_rG, ← hρ] at this; rw [this, Complex.ofReal_re]
  have sm : ‖∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq 0)ᴴ * sy (nq (p + q)) (bq (-(p + q))))) * t‖ ≤ Sp ρ lm p * (sn ρ A * sn ρ (bq (-p))ᴴ) := by
    unfold Sp; rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (l1 q)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (l1 q)) tn (norm_nonneg _) (mul_nonneg (l1 q) (add_nonneg (mul_nonneg (add_nonneg (sn_nn _) (by positivity)) (sn_nn _)) (by positivity)))
    refine (norm_add_le _ _).trans ?_
    have k := cb (p + q)
    have k2 : ‖(1/2:ℂ) * ((Nn L)⁻¹ : ℂ) * (a:ℂ)‖ ≤ (1/2) * (1 / Nn L) := by
      rw [norm_mul, norm_mul, half, nNi, Complex.norm_real, Real.norm_of_nonneg a0.le, one_div (Nn L)]; exact mul_le_of_le_one_right (show (0:ℝ) ≤ 1/2 * (Nn L)⁻¹ by positivity) a1
    linarith
  have rm : ‖ex ρ (Aᴴ * Rem lm p)‖ ≤ sn ρ A * sn ρ (Rem lm p) := sn_cs st _ _
  have fin : (a:ℂ) * ((sn ρ A ^ 2 : ℝ):ℂ) = Tn ρ ν lm p A - (a:ℂ) * ex ρ (Aᴴ * Rem lm p) + ∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq 0)ᴴ * sy (nq (p + q)) (bq (-(p + q))))) * t := by rw [T1, dA]; ring
  have g := congrArg norm fin
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg (sq_nonneg _)] at g
  have r' : ‖(a:ℂ) * ex ρ (Aᴴ * Rem lm p)‖ ≤ sn ρ A * sn ρ (Rem lm p) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0.le]; exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans rm
  rw [g]; exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl r')) sm).trans (le_of_eq (by ring)))
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.one_mode
