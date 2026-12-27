/-
FH.HX_XS: one nonzero mode for an abstract system, (H41) and the estimate before (H42): `one_mode`; port of FH.HX_TY.
-/
import FH.HX_XR
import FH.HX_TY

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (brk_star mul3 N1 pinf0)

section S
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [SysN L n]
variable {β : ℝ}
lemma esc {P C c g E X : ℝ} (c1 : 1 ≤ c + 2) (g0 : 0 ≤ g) (X0 : 0 ≤ X) (h1 : P ≤ 4000000 * C^2 * (1 + g) * E) (h2 : E ≤ (c + 2) * X) : P ≤ 4000000 * (C * (c + 2))^2 * (1 + g) * X := by
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
  have : c + 2 ≤ (c + 2)^2 := by nlinarith
  have := mul_le_mul_of_nonneg_right this (show 0 ≤ 4000000 * C^2 * (1 + g) * X by positivity)
  linarith
lemma sn_nqs {ρ : Matrix n n ℂ} (p : HI.Site L) : sn ρ (nq n p)ᴴ = sn ρ (nq n p) := by unfold sn; rw [conjTranspose_conjTranspose, nqs, nq_comm]
/-- `A_p = n_p B†` -/
def Ap (n : Type) [Fintype n] [DecidableEq n] [SysN L n] (p : HI.Site L) : Matrix n n ℂ := nq n p * (bq n (0 : HI.Site L))ᴴ
/-- (H41) -/
lemma en_Ap {cE : ℝ} (eb : EnB L n β cE) (hβ : Nn L ≤ β) (p : HI.Site L) :
    EG β (two (Hs L n)) (Ap n p ⊗ₖ bq n (0 : HI.Site L)) + (dG β (two (Hs L n)) (Ap n p ⊗ₖ bq n (0 : HI.Site L)) + dG β (two (Hs L n)) (Ap n p ⊗ₖ bq n (0 : HI.Site L))ᴴ) / β ≤ (cE + 2) * (400 * (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L) := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have r0 := sn_nn (ρ := rG β (Hs L n)) (nq n p)
  have r1 : sn (rG β (Hs L n)) (nq n p) ≤ 3 := (sn_le st _).trans (nq_le p)
  have P0 := pinf0 p
  have i1 : 1 / Nn L ≤ 1 := by rw [div_le_iff₀ N0, one_mul]; exact N1
  have i0 : 0 < 1 / Nn L := by positivity
  have d1 : dG β (Hs L n) (Ap n p) ≤ 7 * sn (rG β (Hs L n)) (nq n p) + 1 / Nn L := by
    have e : (Ap n p : Matrix n n ℂ) = (bq n (0 : HI.Site L))ᴴ * nq n p + ((Nn L)⁻¹ : ℂ) • (bq n (-p))ᴴ := by
      have := nq_bs (L := L) (n := n) p 0; rw [zero_sub] at this; rw [← this]; unfold Ap brk; abel
    have k : sn (rG β (Hs L n)) (Ap n p) ≤ sn (rG β (Hs L n)) (nq n p) + 1 / Nn L := by
      rw [e]; refine (sn_add st _ _).trans (add_le_add ((sn_mul st _ _).trans (mul_le_of_le_one_left r0 (opN_bs (L := L) 0))) ?_)
      rw [sn_smul st, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_bs _))
    rw [dG_sn2]; have := pow_le_pow_left₀ (sn_nn _) k 2; nlinarith
  have d2 : dG β (Hs L n) (Ap n p)ᴴ ≤ 3 * sn (rG β (Hs L n)) (nq n p) := by
    rw [dG_sn2]; unfold Ap; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have k : sn (rG β (Hs L n)) (bq n (0 : HI.Site L) * (nq n p)ᴴ) ≤ sn (rG β (Hs L n)) (nq n p) := by
      rw [← sn_nqs p]; exact (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b (L := L) 0))
    have := pow_le_pow_left₀ (sn_nn _) k 2; nlinarith
  have E1 : EG β (Hs L n) (Ap n p) ≤ (cE + 7) * (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L := by
    have h1 := (H_2_2_proof _ (Hs L n) (Ap n p) β Hs_h β0).2
    have h2 := congrArg Complex.re h1; rw [Complex.ofReal_re, gib_rG] at h2
    have h3 := (Complex.re_le_norm _).trans (show ‖ex (rG β (Hs L n)) (brk (Ap n p)ᴴ (brk (Hs L n) (Ap n p)))‖ ≤ _ from eb.ap p)
    have h4 := EG_ge (L := L) hβ (Ap n p : Matrix n n ℂ)ᴴ
    rw [conjTranspose_conjTranspose] at h4
    have h5 : dG β (Hs L n) (Ap n p) / Nn L ≤ (7 * sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L := div_le_div_of_nonneg_right d1 N0.le
    have : (cE + 7) * (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L = cE * (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L + (7 * sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / Nn L + (7 * pinf p + 6 * (1 / Nn L)) / Nn L := by ring
    have : 0 ≤ (7 * pinf p + 6 * (1 / Nn L)) / Nn L := by positivity
    rw [‹(cE + 7) * _ / Nn L = _›]; linarith
  refine (en_prod eb hβ (Ap n p) (by have := eb.c1; positivity) E1).trans ?_
  rw [← add_div, mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ N0.le
  have c1 := eb.c1
  have q := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (show 0 ≤ cE + 2 by linarith)
  have z1 : 0 ≤ (cE - 1) * pinf p := mul_nonneg (by linarith) P0
  have z2 : 0 ≤ (cE - 1) * sn (rG β (Hs L n)) (nq n p) := mul_nonneg (by linarith) r0
  have z3 : 0 ≤ (cE - 1) * (1 / Nn L) := mul_nonneg (by linarith) i0.le
  nlinarith

/-- remainder -/
def Rem (lm : HI.Site L → ℝ) (p : HI.Site L) : Matrix n n ℂ := ∑ q, (if q = 0 then 0 else (lm q : ℂ)) • (nq n (p + q) * (bq n q)ᴴ)
/-- `N⁻¹∑λ + ∑λ|ĉ|` -/
def Sp (ρ : Matrix n n ℂ) (lm : HI.Site L → ℝ) (p : HI.Site L) : ℝ := ∑ q, lm q * ((sn ρ (nq n (p + q)) + 1 / Nn L) * sn ρ (bq n (-(p + q))) + 1 / Nn L)
set_option maxHeartbeats 4000000 in
/-- **one mode** -/
theorem one_mode {cE : ℝ} (eb : EnB L n β cE) (hβ : Nn L ≤ β) {ν : ℝ} {lm : HI.Site L → ℝ} {Cf : ℝ} (l0 : lm 0 = 1) (l1 : ∀ q, 0 ≤ lm q) (hC : 1 ≤ Cf)
    (ha : 0.02 ≤ (HI.gib β (Hs L n) (Pop (bs L n))).re) (p : HI.Site L) (F0 : FI L n β ν Cf lm p) (hp : ∀ q, lm q ≠ 0 → p + q ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    sn (rG β (Hs L n)) (Ap n p) ^ 2 ≤ 2000000 * (Cf * (cE + 2)) / Nn L * (θ * (1 + gp (rG β (Hs L n)) ν lm p) + (pinf p + sn (rG β (Hs L n)) (nq n p) + 1 / Nn L) / θ)
      + 2500 * (sn (rG β (Hs L n)) (Rem lm p) + Sp (rG β (Hs L n)) lm p * sn (rG β (Hs L n)) (bq n (-p))ᴴ) ^ 2 := by
  have N0 := Nn_pos (L := L); have β0 := N0.trans_le hβ
  have st := rG_state (Hs_h (L := L) (n := n)) β
  have aC := aP_re (L := L) (n := n) β
  have F := F0 (Ap n p) (by unfold Ap; have := (nq_chg (n := n) p).mul (bp_chg (0 : HI.Site L)).star; simpa using this)
  have E1 := en_Ap eb hβ p
  set ρ := rG β (Hs L n) with hρ
  set a : ℝ := (HI.gib β (Hs L n) (Pop (bs L n))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have a1 : a ≤ 1 := by
    have : a = dG β (Hs L n) (bq n (0 : HI.Site L)) := rfl
    rw [this, dG_sn2]; exact pow_le_one₀ (sn_nn _) ((sn_le st _).trans (opN_b (L := L) 0))
  set A : Matrix n n ℂ := Ap n p with hA
  have w0 := sn_nn (ρ := ρ) (bq n (-p))ᴴ
  have y0 := sn_nn (ρ := ρ) A
  have S0 : 0 ≤ Sp ρ lm p := Finset.sum_nonneg fun q _ => mul_nonneg (l1 q) (add_nonneg (mul_nonneg (add_nonneg (sn_nn _) (by positivity)) (sn_nn _)) (by positivity))
  have k3 : 1 ≤ cE + 2 := by linarith [eb.c1]
  have g0 := gp_nn ρ ν lm p
  have F' : Nn L * ‖Tn ρ ν lm p A‖^2 ≤ 4000000 * (Cf * (cE + 2))^2 * (1 + gp ρ ν lm p) * (400 * (pinf p + sn ρ (nq n p) + 1 / Nn L) / Nn L) := by
    exact esc (by linarith [eb.c1]) g0 (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (add_nonneg (pinf0 p) (sn_nn _)) (one_div_nonneg.mpr N0.le))) N0.le) F E1
  refine Pm.om_num N1 ha y0 (add_nonneg (sn_nn _) (mul_nonneg S0 w0)) (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hC k3) g0 (pinf0 p) (sn_nn _) hθ F' le_rfl ?_
  -- the identity
  have half : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have s1 : ∀ q, sy (nq n (p + q)) (bq n q)ᴴ = nq n (p + q) * (bq n q)ᴴ - ((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • (bq n (-p))ᴴ := fun q => by
    have := nq_bs (L := L) (n := n) (p + q) q; rw [show q - (p + q) = -p by abel] at this
    rw [← smul_smul, ← this]; unfold sy brk; module
  have s2 : ∀ k : HI.Site L, sy (nq n k) (bq n (-k)) = nq n k * bq n (-k) + ((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • bq n (0 : HI.Site L) := fun k => by
    have := nq_b (L := L) (n := n) k (-k); rw [neg_add_cancel] at this
    have e : (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) • bq n (0 : HI.Site L)) = -((1/2:ℂ) • brk (nq n k) (bq n (-k))) := by rw [this]; module
    rw [e]; unfold sy brk; module
  have cb : ∀ k : HI.Site L, ‖ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nq n k) (bq n (-k)))‖ ≤ (sn ρ (nq n k) + 1 / Nn L) * sn ρ (bq n (-k)) + (1/2) * (1 / Nn L) := fun k => by
    rw [s2, mul_add, ex_add', mul_smul_comm, ex_smul']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have e : (bq n (0 : HI.Site L))ᴴ * (nq n k * bq n (-k)) = ((nq n k)ᴴ * bq n (0 : HI.Site L))ᴴ * bq n (-k) := by rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
      rw [e]; refine (sn_cs st _ _).trans (mul_le_mul_of_nonneg_right ?_ (sn_nn _))
      have f : (nq n k : Matrix n n ℂ)ᴴ * bq n (0 : HI.Site L) = bq n (0 : HI.Site L) * (nq n k)ᴴ + (-((Nn L)⁻¹ : ℂ)) • bq n (-k) := by
        have := nq_b (L := L) (n := n) (-k) 0; rw [zero_add] at this; rw [← this, nqs]; unfold brk; abel
      rw [f]; refine (sn_add st _ _).trans (add_le_add ?_ ?_)
      · rw [← sn_nqs k]; exact (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) (opN_b (L := L) 0))
      · rw [sn_smul st, norm_neg, nNi, one_div]; exact mul_le_of_le_one_right (inv_pos.mpr N0).le ((sn_le st _).trans (opN_b _))
    · rw [norm_mul, norm_mul, half, nNi, one_div (Nn L)]
      have : ‖ex ρ ((bq n (0 : HI.Site L))ᴴ * bq n (0 : HI.Site L))‖ ≤ 1 := (FH.HX.Pm.ex_le st _).trans ((opN_mul _ _).trans (mul_le_one₀ (opN_bs (L := L) 0) (opN_nonneg _) (opN_b (L := L) 0)))
      exact mul_le_of_le_one_right (show (0:ℝ) ≤ 1/2 * (Nn L)⁻¹ by positivity) this
  set t : ℂ := ex ρ (Aᴴ * (bq n (-p))ᴴ) with ht
  have tn : ‖t‖ ≤ sn ρ A * sn ρ (bq n (-p))ᴴ := sn_cs st _ _
  have T1 : Tn ρ ν lm p A = (a:ℂ) * (ex ρ (Aᴴ * A) + ex ρ (Aᴴ * Rem lm p)) - ∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nq n (p + q)) (bq n (-(p + q))))) * t := by
    have e1 : ∀ q, (lm q : ℂ) * (aP L ρ * ex ρ (Aᴴ * sy (nt n ν (p + q)) (bq n q)ᴴ) - ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nt n ν (p + q)) (bq n (-(p + q)))) * ex ρ (Aᴴ * (bq n (-p))ᴴ)) =
        (a:ℂ) * ((lm q : ℂ) * ex ρ (Aᴴ * (nq n (p + q) * (bq n q)ᴴ))) - (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nq n (p + q)) (bq n (-(p + q))))) * t := fun q => by
      by_cases z : lm q = 0
      · rw [z]; push_cast; ring
      · rw [nt_ne (hp q z), s1, mul_sub Aᴴ, ex_sub', mul_smul_comm, ex_smul', ← ht, aC]; ring
    have e2 : ∑ q, (lm q : ℂ) * ex ρ (Aᴴ * (nq n (p + q) * (bq n q)ᴴ)) = ex ρ (Aᴴ * A) + ex ρ (Aᴴ * Rem lm p) := by
      unfold Rem; rw [Finset.mul_sum, ex_sum', ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : HI.Site L)), ← Finset.add_sum_erase _ (fun q => ex ρ (Aᴴ * (if q = 0 then 0 else (lm q : ℂ)) • (nq n (p + q) * (bq n q)ᴴ))) (Finset.mem_univ (0 : HI.Site L))]
      rw [if_pos rfl, zero_smul, mul_zero, l0, add_zero]
      have z : ex ρ (0 : Matrix n n ℂ) = 0 := by unfold ex; rw [mul_zero, trace_zero]
      rw [z, zero_add]; push_cast; rw [one_mul]; congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [if_neg (Finset.ne_of_mem_erase hq), mul_smul_comm, ex_smul']
    unfold Tn; simp only [e1]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e2]
  have dA : ex ρ (Aᴴ * A) = ((sn ρ A ^ 2 : ℝ):ℂ) := by
    rw [sn_sq st]; have := gib_re (L := L) (β := β) A; rw [gib_rG, ← hρ] at this; rw [this, Complex.ofReal_re]
  have sm : ‖∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nq n (p + q)) (bq n (-(p + q))))) * t‖ ≤ Sp ρ lm p * (sn ρ A * sn ρ (bq n (-p))ᴴ) := by
    unfold Sp; rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (l1 q)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (l1 q)) tn (norm_nonneg _) (mul_nonneg (l1 q) (add_nonneg (mul_nonneg (add_nonneg (sn_nn _) (by positivity)) (sn_nn _)) (by positivity)))
    refine (norm_add_le _ _).trans ?_
    have k := cb (p + q)
    have k2 : ‖(1/2:ℂ) * ((Nn L)⁻¹ : ℂ) * (a:ℂ)‖ ≤ (1/2) * (1 / Nn L) := by
      rw [norm_mul, norm_mul, half, nNi, Complex.norm_real, Real.norm_of_nonneg a0.le, one_div (Nn L)]; exact mul_le_of_le_one_right (show (0:ℝ) ≤ 1/2 * (Nn L)⁻¹ by positivity) a1
    linarith
  have rm : ‖ex ρ (Aᴴ * Rem lm p)‖ ≤ sn ρ A * sn ρ (Rem lm p) := sn_cs st _ _
  have fin : (a:ℂ) * ((sn ρ A ^ 2 : ℝ):ℂ) = Tn ρ ν lm p A - (a:ℂ) * ex ρ (Aᴴ * Rem lm p) + ∑ q, (lm q : ℂ) * (((1/2:ℂ) * ((Nn L)⁻¹ : ℂ)) * a + ex ρ ((bq n (0 : HI.Site L))ᴴ * sy (nq n (p + q)) (bq n (-(p + q))))) * t := by rw [T1, dA]; ring
  have g := congrArg norm fin
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a0.le, Real.norm_of_nonneg (sq_nonneg _)] at g
  have r' : ‖(a:ℂ) * ex ρ (Aᴴ * Rem lm p)‖ ≤ sn ρ A * sn ρ (Rem lm p) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0.le]; exact (mul_le_of_le_one_left (norm_nonneg _) a1).trans rm
  rw [g]; exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl r')) sm).trans (le_of_eq (by ring)))
end S
end FH.HX.Pe
#print axioms FH.HX.Pe.one_mode
