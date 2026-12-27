/-
FH.HX_XH: Step 2 of Proposition H.15 for the electron model: the failure density of a filtered Gibbs state is `O(ε²)`, uniformly in `ε` (`boot`).
-/
import FH.HX_XF
import FH.HX_XG

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr)

section G
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
/-- entropy bound -/
lemma ent_g {σ : Matrix n n ℂ} (h : IsState σ) : -Real.log (Fintype.card n) ≤ (HI.fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re := by
  have h0 : Herm (0 : Matrix n n ℂ) := by unfold Herm; exact conjTranspose_zero
  have a := gib_var h0 h one_pos
  have p : pf 1 (0 : Matrix n n ℂ) = Fintype.card n := by
    unfold pf gexp; rw [show HI.fcal (0 : Matrix n n ℂ) (fun x => ((Real.exp (-1 * x) : ℝ):ℂ)) = 1 from ?_]
    · rw [trace_one]; exact Complex.natCast_re _
    · have : ∀ i, eE (0 : Matrix n n ℂ) h0 i = 0 := fun i => by
        rw [← eE_form h0 i]; unfold ev act; simp
      rw [← fcal_one h0]; exact fcal_ext h0 fun i => by rw [this]; simp
  rw [p] at a; unfold freeE at a
  unfold ex at a; rw [mul_zero, trace_zero, Complex.zero_re, zero_add, inv_one, one_mul, one_mul] at a; exact a
/-- (H4) and the entropy bound: the excess of a filtered state -/
lemma exc_f {K G : Matrix n n ℂ} {β N : ℝ} (hK : Herm K) (N0 : 1 ≤ N) (hβ : N ≤ β) (hc : Real.log (Fintype.card n) ≤ 8 * N) (g1 : opN G ≤ 1) (hd : (N⁻¹)^4 ≤ dG β K G) :
    excess K ((((ex (rG β K) (Gᴴ * G)).re)⁻¹ : ℂ) • (G * rG β K * Gᴴ)) ≤ EG β K G / dG β K G + 12 := by
  have Np : 0 < N := by linarith
  have β0 : 0 < β := by linarith
  have p0 : 0 < dG β K G := lt_of_lt_of_le (by positivity) hd
  have e : (ex (rG β K) (Gᴴ * G)).re = dG β K G := by unfold dG; rw [gib_rG]
  have st := rG_state hK β
  have sσ := st_conj st G (by rw [e]; exact p0)
  have fr := trial0 (G := G) hK β0 p0
  set σ := ((((ex (rG β K) (Gᴴ * G)).re)⁻¹ : ℂ) • (G * rG β K * Gᴴ)) with hσ
  set p := dG β K G
  have g2 : (opN G)^2 ≤ 1 := pow_le_one₀ (opN_nonneg _) g1
  have bi : β⁻¹ * N ≤ 1 := by rw [inv_mul_le_iff₀ β0]; linarith
  have lg : Real.log ((opN G)^2 / p) ≤ 4 * N := by
    have gp : 0 < opN G := by
      refine lt_of_le_of_ne (opN_nonneg _) fun h => ?_
      have := (Complex.re_le_norm _).trans ((FH.HX.Pm.ex_le st (Gᴴ * G)).trans (opN_mul _ _)); rw [← h, mul_zero, e] at this; linarith
    have a : (opN G)^2 / p ≤ N^4 := by
      rw [div_le_iff₀ p0]; have := mul_le_mul_of_nonneg_left hd (show 0 ≤ N^4 by positivity)
      rw [← mul_pow, mul_inv_cancel₀ Np.ne', one_pow] at this; linarith
    refine (Real.log_le_log (by positivity) a).trans ?_
    rw [Real.log_pow]; have := Real.log_le_sub_one_of_pos Np; push_cast; linarith
  have t3 : β⁻¹ * Real.log ((opN G)^2 / p) ≤ 4 := by
    have := mul_le_mul_of_nonneg_left lg (inv_pos.mpr β0).le; linarith
  have t4 : -8 ≤ β⁻¹ * (HI.fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re := by
    have a := mul_le_mul_of_nonneg_left (ent_g sσ) (inv_pos.mpr β0).le
    have b := mul_le_mul_of_nonneg_left hc (inv_pos.mpr β0).le
    linarith
  have t1 : -(β⁻¹ * Real.log (pf β K)) ≤ gs K := by
    have a := mul_le_mul_of_nonneg_left (pf_bd hK β0).1 (inv_pos.mpr β0).le
    rw [mul_neg, inv_mul_cancel_left₀ β0.ne'] at a; linarith
  unfold freeE at fr; unfold excess; linarith
end G

lemma fS_num {C ε N p E X r : ℝ} (hC : 0 ≤ C) (e1 : ε ≤ 1) (N1 : 1 ≤ N) (p0 : 0 < p) (X0 : 0 ≤ X) (hX : X ≤ E / p + 12) (hr : r ≤ C * ε^2 * (ε + X / N)) :
    N * (p * r) ≤ (C + 1) * ε^2 * (13 * N * p + E) := by
  have N0 : 0 < N := by linarith
  have a : p * X ≤ E + 12 * p := by
    have := mul_le_mul_of_nonneg_left hX p0.le
    rwa [mul_add, mul_div_cancel₀ _ p0.ne', mul_comm p 12] at this
  have b : p ≤ N * p := le_mul_of_one_le_left p0.le N1
  have c : 0 ≤ p * X := by positivity
  have d : N * p * ε + p * X ≤ 13 * N * p + E := by
    have : N * p * ε ≤ N * p := mul_le_of_le_one_right (by positivity) e1
    linarith
  have e : N * (p * (C * ε^2 * (ε + X / N))) = C * ε^2 * (N * p * ε + p * X) := by field_simp
  have T0 : 0 ≤ 13 * N * p + E := by have : 0 ≤ N * p := by positivity
                                     linarith
  have s0 := sq_nonneg ε
  calc N * (p * r) ≤ N * (p * (C * ε^2 * (ε + X / N))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr p0.le) N0.le
    _ = C * ε^2 * (N * p * ε + p * X) := e
    _ ≤ C * ε^2 * (13 * N * p + E) := mul_le_mul_of_nonneg_left d (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) s0) T0
section M
variable {D : Local} (hD : D.Good)
include hD
/-- failures of a filtered state by its energy -/
theorem fS_E : ∃ C ε1 : ℝ, 1 ≤ C ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ, |μ| ≤ 1 → ∀ β, Nn L ≤ β → ∀ G : FOp L, opN G ≤ 1 →
    ((Nn L)⁻¹)^4 ≤ dG β (Hmu D L ε μ) G → fS D (rG β (Hmu D L ε μ)) G ≤ C * ε^2 * (13 * Nn L * dG β (Hmu D L ε μ) G + EG β (Hmu D L ε μ) G) := by
  obtain ⟨C, ε1, hC, h1, h1', H⟩ := H_3_proof hD
  refine ⟨C + 1, ε1, by linarith, h1, h1', fun ε e0 el L nz hev hL4 μ hμ β hβ G g1 hp => ?_⟩
  have hN := Nn_pos (L := L)
  have N1 : 1 ≤ Nn L := by
    have : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    unfold Nn; exact one_le_pow₀ this
  have hK := Hmu_herm D L ε μ
  have p0 : 0 < dG β (Hmu D L ε μ) G := lt_of_lt_of_le (by positivity) hp
  have e : (ex (rG β (Hmu D L ε μ)) (Gᴴ * G)).re = dG β (Hmu D L ε μ) G := by unfold dG; rw [gib_rG]
  have st := rG_state hK β
  have x := exc_f hK N1 hβ (log_fock L) g1 hp
  have f := fS_st hD st (V := G) (by rw [e]; exact p0)
  have sσ := st_conj st G (by rw [e]; exact p0)
  have h3 := ((H ε e0 el L nz hev hL4 μ hμ).1 _ sσ).1
  set σ := ((((ex (rG β (Hmu D L ε μ)) (Gᴴ * G)).re)⁻¹ : ℂ) • (G * rG β (Hmu D L ε μ) * Gᴴ))
  have X0 : 0 ≤ excess (Hmu D L ε μ) σ := by have := ex_ge_gs sσ (Hmu D L ε μ); unfold excess; linarith
  rw [f, e]
  exact fS_num hC (el.trans h1') N1 p0 X0 x h3
end M
end FH.HX.Pe
#print axioms FH.HX.Pe.fS_E
