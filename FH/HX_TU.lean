/-
FH.HX_TU: the field inequality for the pure model: (H3), (G4) and (H35) together: `field_ineq`.
-/
import FH.HX_TS
import FH.H_Fin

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
lemma aP_re (β μ : ℝ) : aP (rG β (Hm L μ)) = ((HI.gib β (Hm L μ) (Pop (bS L))).re : ℂ) := by
  have := gib_re (β := β) (μ := μ) (bq (0 : HI.Site L)); rw [gib_rG] at this; exact this
/-- real-space kernel -/
def fk (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) (x : HI.Site L) : ℂ := ∑ q, (mk lm e.2 q * chi q e.1) * (((Nn L)⁻¹ : ℂ) * conj (chi (p + q) x))
lemma Vf_x (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : Vf ν lm p e = ∑ x, fk lm p e x • ((nx x : SOp L) - (ν:ℂ) • 1) := by
  unfold Vf fk; simp only [nt_four, Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
lemma fk_le {lm : HI.Site L → ℝ} {Cf : ℝ} (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖mk lm j q‖ ≤ Cf) (p : HI.Site L) (e : Link L) (x : HI.Site L) : ‖fk lm p e x‖ ≤ Cf := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (h e.2)); rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [norm_mul, norm_mul, norm_mul, chi_n1, RCLike.norm_conj, chi_n1, nNi]; ring
lemma nx_brb (x z : HI.Site L) (ν : ℂ) : brk ((nx x : SOp L) - ν • 1) (bS L z) = if x = z then -bS L z else 0 := by
  rw [brk_1l]
  have h := congrArg conjTranspose (nx_br (L := L) x z)
  rw [brk_star, conjTranspose_conjTranspose, nx_h] at h
  have e : brk (nx x : SOp L) (bS L z) = -brk (bS L z) (nx x) := by unfold brk; abel
  rw [e, h]; split_ifs
  · rw [conjTranspose_conjTranspose]
  · rw [conjTranspose_zero, neg_zero]
lemma Vf_normal (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) (ρ : SOp L) : sn ρ (Vf ν lm p e)ᴴ = sn ρ (Vf ν lm p e) := by
  have c : Commute (Vf ν lm p e)ᴴ (Vf ν lm p e) := by
    unfold Vf; rw [conjTranspose_sum]; refine Commute.sum_left _ _ _ fun q _ => Commute.sum_right _ _ _ fun q' _ => ?_
    rw [conjTranspose_smul, nts]; exact (Commute.smul_left (Commute.smul_right (show Commute (nt ν (-(p + q))) (nt ν (p + q')) from nt_comm ν _ _) _) _)
  unfold sn; rw [conjTranspose_conjTranspose, c.eq]
lemma Vf_chg (lm : HI.Site L → ℝ) (p : HI.Site L) (e : Link L) : Chg 0 (Vf ν lm p e) := Chg.sum _ fun q => (nt_chg ν _).smul _
/-- size of the first offset -/
lemma cB_le {ρ : SOp L} (st : IsState ρ) {lm : HI.Site L → ℝ} {Cf : ℝ} (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖mk lm j q‖ ≤ Cf) (p : HI.Site L) (e : Link L) (z : HI.Site L) :
    ‖cB ρ (Vf ν lm p e) z‖ ≤ sn ρ (Vf ν lm p e) + Cf := by
  set V := Vf ν lm p e with hV
  have b : brk V (bS L z) = (-fk lm p e z) • bS L z := by
    rw [hV, Vf_x, brk_suml', Finset.sum_eq_single z]
    · rw [brk_sml, nx_brb, if_pos rfl, smul_neg, neg_smul]
    · intro x _ hx; rw [brk_sml, nx_brb, if_neg hx, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have s : sy V (bS L z) = bS L z * V + (1/2:ℂ) • ((-fk lm p e z) • bS L z) := by rw [← b]; unfold sy brk; module
  have B1 : opN (bq (0 : HI.Site L))ᴴ ≤ 1 := opN_bs 0
  unfold cB; rw [s, mul_add, ex_add', mul_smul_comm, mul_smul_comm, ex_smul', ex_smul']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have := sn_cs3 st 1 ((bq 0)ᴴ * bS L z) V
    rw [conjTranspose_one, one_mul, sn_one st, one_mul, mul_assoc] at this
    exact this.trans (mul_le_of_le_one_left (sn_nn _) ((opN_mul _ _).trans (mul_le_one₀ B1 (opN_nonneg _) (bS_le z))))
  · have k := (ex_le st ((bq 0)ᴴ * bS L z)).trans ((opN_mul _ _).trans (mul_le_one₀ B1 (opN_nonneg _) (bS_le z)))
    have f := fk_le h p e z
    have : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    rw [norm_mul, norm_mul, norm_neg, this]
    have := mul_le_mul f k (norm_nonneg _) ((norm_nonneg _).trans f); have := norm_nonneg (fk lm p e z); have := norm_nonneg (ex ρ ((bq 0)ᴴ * bS L z)); nlinarith
/-- two-layer seminorm of one layer -/
lemma sn_two (V : SOp L) : sn (rG β (two (Hm L μ))) (l1 V) = sn (rG β (Hm L μ)) V ∧ sn (rG β (two (Hm L μ))) (l2 V) = sn (rG β (Hm L μ)) V := by
  have o : ex (rG β (Hm L μ)) (1 : SOp L) = 1 := ex_one (rG_state (Hm_h μ) β)
  have k := fun A B : SOp L => ex_kr (β := β) (μ := μ) A B A B
  constructor
  · have := k V 1; rw [gib_rG, conjTranspose_one, mul_one, o, mul_one] at this; unfold sn l1; rw [this]
  · have := k 1 V; rw [gib_rG, conjTranspose_one, mul_one, o, one_mul] at this; unfold sn l2; rw [this]
lemma sn_Wc (V : SOp L) (o : ℂ) : sn (rG β (two (Hm L μ))) (Wc V o) ≤ 2 * sn (rG β (Hm L μ)) V + ‖o‖ := by
  have st := rG_state (two_he (Hm_h (L := L) μ)) β
  unfold Wc; refine (sn_sub st _ _).trans (add_le_add ((sn_add st _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
  · rw [(sn_two V).1, (sn_two V).2]; ring
  · rw [sn_smul st, sn_one st, mul_one]
lemma Wc_star (V : SOp L) (o : ℂ) : (Wc V o)ᴴ = Wc Vᴴ (conj o) := by
  unfold Wc; rw [conjTranspose_sub, conjTranspose_add, ← l1_star, ← l2_star, conjTranspose_smul, conjTranspose_one]; rfl
/-- cost of the modes -/
def gp (ρ : SOp L) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : ℝ := ∑ j : Bool, ∑ q, ‖mk lm j q‖^2 * sn ρ (nt ν (p + q)) ^ 2
lemma gp_nn (ρ : SOp L) (ν : ℝ) (lm : HI.Site L → ℝ) (p : HI.Site L) : 0 ≤ gp ρ ν lm p := by unfold gp; positivity
lemma Vf_sum {ρ : SOp L} (st : IsState ρ) (lm : HI.Site L → ℝ) (p : HI.Site L) : ∑ e, sn ρ (Vf ν lm p e) ^ 2 = Nn L * gp ρ ν lm p := by
  rw [Fintype.sum_prod_type_right]; unfold gp; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have := pars_a st fun q => mk lm j q • nt ν (p + q)
  simp only [sn_smul st, mul_pow] at this; rw [← this]; refine Finset.sum_congr rfl fun z _ => ?_
  unfold Vf; congr 2; exact Finset.sum_congr rfl fun q _ => by rw [smul_smul, mul_comm]

set_option maxHeartbeats 2000000 in
/-- **the field inequality** -/
theorem field_ineq (hβ : 0 < β) {lm : HI.Site L → ℝ} {Cf : ℝ} (l0 : lm 0 = 1) (hk : ∀ q : HI.Site L, q ≠ 0 → kap2 q ≠ 0) (hC : 1 ≤ Cf)
    (h : ∀ j, (Nn L)⁻¹ * ∑ q, ‖mk lm j q‖ ≤ Cf) (ha : 0.02 ≤ (HI.gib β (Hm L μ) (Pop (bS L))).re) (p : HI.Site L) {A : SOp L} (hA : Chg 1 A) :
    Nn L * ‖Tn (rG β (Hm L μ)) ν lm p A‖^2 ≤ 4000000 * Cf^2 * (1 + gp (rG β (Hm L μ)) ν lm p) *
      (EG β (two (Hm L μ)) (A ⊗ₖ bq 0) + (dG β (two (Hm L μ)) (A ⊗ₖ bq 0) + dG β (two (Hm L μ)) (A ⊗ₖ bq 0)ᴴ) / β) := by
  have N0 := Nn_pos (L := L)
  have hY : Herm (two (Hm L μ)) := two_he (Hm_h μ)
  have st := rG_state (Hm_h (L := L) μ) β
  have st2 := rG_state hY β
  set ρ := rG β (Hm L μ) with hρ
  set a : ℝ := (HI.gib β (Hm L μ) (Pop (bS L))).re with hadef
  have a0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have aC : aP ρ = (a:ℂ) := aP_re β μ
  have aCn : aP ρ ≠ 0 := by rw [aC]; exact_mod_cast a0.ne'
  let V := Vf ν lm p
  let o : Link L → ℂ := fun e => (cB ρ (V e) e.fst + cB ρ (V e) e.snd) / aP ρ
  have oe : ∀ e, o e * aP ρ = cB ρ (V e) e.fst + cB ρ (V e) e.snd := fun e => div_mul_cancel₀ _ aCn
  let d : Link L → ℂ := fun e => o e + 2 * ν * ∑ x, fk lm p e x
  let f1 : Link L → HI.Site L → ℝ := fun e x => (fk lm p e x).re
  let f2 : Link L → HI.Site L → ℝ := fun e x => (fk lm p e x).im
  let d1 : Link L → ℝ := fun e => (d e).re
  let d2 : Link L → ℝ := fun e => (d e).im
  have We12 : ∀ e, We f1 d1 e + Complex.I • We f2 d2 e = Wc (V e) (o e) := fun e => by
    have i1 : We f1 d1 e + Complex.I • We f2 d2 e = ∑ x, fk lm p e x • n2 x - d e • 1 := by
      unfold We; rw [smul_sub, sub_add_sub_comm, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; simp only [f1, f2]; rw [mul_comm Complex.I]; exact Complex.re_add_im _
      · congr 1; simp only [d1, d2]; rw [mul_comm Complex.I]; exact Complex.re_add_im _
    rw [i1]; unfold Wc; simp only [V]; rw [Vf_x, l1_sum, l2_sum, ← Finset.sum_add_distrib]
    have : ∀ x, l1 (fk lm p e x • ((nx x : SOp L) - (ν:ℂ) • 1)) + l2 (fk lm p e x • ((nx x : SOp L) - (ν:ℂ) • 1)) = fk lm p e x • n2 x - (fk lm p e x * (2 * ν)) • 1 := fun x => by
      rw [l1_smul, l2_smul, sub_eq_add_neg, ← neg_smul, l1_add, l2_add, l1_smul, l2_smul]
      have o1 : l1 (1 : SOp L) = 1 := by unfold l1; exact one_kronecker_one
      have o2 : l2 (1 : SOp L) = 1 := by unfold l2; exact one_kronecker_one
      rw [o1, o2]; unfold n2; module
    simp only [this]; rw [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul]; simp only [d]; module
  have hFe : Fe f1 d1 + Complex.I • Fe f2 d2 = ∑ e, (1/2:ℂ) • (Wc (V e) (o e) * Je (bS L) e + Je (bS L) e * Wc (V e) (o e)) := by
    unfold Fe; rw [smul_comm, ← smul_add, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← We12]; congr 1; rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  set U : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := A ⊗ₖ bq 0 with hU
  set E := EG β (two (Hm L μ)) U + (dG β (two (Hm L μ)) U + dG β (two (Hm L μ)) Uᴴ) / β with hE
  have key : HI.gib β (two (Hm L μ)) (Uᴴ * Fe f1 d1) + Complex.I * HI.gib β (two (Hm L μ)) (Uᴴ * Fe f2 d2) = -(Complex.I * ((Nn L : ℂ) * Tn ρ ν lm p A)) := by
    rw [← gib_smul', ← gib_add', ← mul_smul_comm, ← mul_add, hFe, Finset.mul_sum, gib_sum]
    have : ∀ e, HI.gib β (two (Hm L μ)) (Uᴴ * ((1/2:ℂ) • (Wc (V e) (o e) * Je (bS L) e + Je (bS L) e * Wc (V e) (o e)))) = Complex.I * (Gc ρ A (V e) e.fst - Gc ρ A (V e) e.snd) := fun e => edge hA (Vf_chg lm p e) e (oe e)
    simp only [this]; rw [← Finset.mul_sum, contr (rG_mom β μ) l0 hk p A]; ring
  -- field sizes
  set g := gp ρ ν lm p with hg
  have g0 : 0 ≤ g := gp_nn _ _ _ _
  have o1 : ∀ e, ‖o e‖ ≤ 100 * sn ρ (V e) + 100 * Cf := fun e => by
    have k1 := cB_le (ν := ν) st h p e e.fst; have k2 := cB_le (ν := ν) st h p e e.snd
    have k3 := norm_add_le (cB ρ (V e) e.fst) (cB ρ (V e) e.snd)
    simp only [o]; rw [norm_div, aC, Complex.norm_real, Real.norm_of_nonneg a0.le, div_le_iff₀ a0]
    have k4 : 0 ≤ sn ρ (V e) + Cf := add_nonneg (sn_nn _) (by linarith)
    have k5 : ‖cB ρ (V e) e.fst + cB ρ (V e) e.snd‖ ≤ 2 * (sn ρ (V e) + Cf) := by linarith
    nlinarith
  have wb : ∀ e, sn (rG β (two (Hm L μ))) (Wc (V e) (o e)) ≤ 102 * sn ρ (V e) + 100 * Cf ∧ sn (rG β (two (Hm L μ))) (Wc (V e) (o e))ᴴ ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    constructor
    · have := sn_Wc (β := β) (μ := μ) (V e) (o e); have := o1 e; linarith
    · rw [Wc_star]; have := sn_Wc (β := β) (μ := μ) (V e)ᴴ (conj (o e)); rw [RCLike.norm_conj, ← hρ, Vf_normal] at this; have := o1 e; linarith
  have half : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
  have w1 : ∀ e, sn (rG β (two (Hm L μ))) (We f1 d1 e) ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    have : We f1 d1 e = (1/2:ℂ) • (Wc (V e) (o e) + (Wc (V e) (o e))ᴴ) := by
      rw [← We12, conjTranspose_add, conjTranspose_smul, show (We f1 d1 e)ᴴ = _ from We_h f1 d1 e, show (We f2 d2 e)ᴴ = _ from We_h f2 d2 e, Complex.star_def, Complex.conj_I]; module
    rw [this, sn_smul st2, half]; have := sn_add st2 (Wc (V e) (o e)) (Wc (V e) (o e))ᴴ; have := wb e; linarith
  have w2 : ∀ e, sn (rG β (two (Hm L μ))) (We f2 d2 e) ≤ 102 * sn ρ (V e) + 100 * Cf := fun e => by
    have : Complex.I • We f2 d2 e = (1/2:ℂ) • (Wc (V e) (o e) - (Wc (V e) (o e))ᴴ) := by
      rw [← We12, conjTranspose_add, conjTranspose_smul, show (We f1 d1 e)ᴴ = _ from We_h f1 d1 e, show (We f2 d2 e)ᴴ = _ from We_h f2 d2 e, Complex.star_def, Complex.conj_I]; module
    have i : sn (rG β (two (Hm L μ))) (Complex.I • We f2 d2 e) = sn (rG β (two (Hm L μ))) (We f2 d2 e) := by rw [sn_smul st2, Complex.norm_I, one_mul]
    rw [← i, this, sn_smul st2, half]; have := sn_sub st2 (Wc (V e) (o e)) (Wc (V e) (o e))ᴴ; have := wb e; linarith
  have vs : ∑ e, sn ρ (V e) ^ 2 = Nn L * g := Vf_sum st lm p
  have C2 : 1 ≤ Cf^2 := one_le_pow₀ hC
  have chi : ∀ (f : Link L → HI.Site L → ℝ) (d : Link L → ℝ), (∀ e x, |f e x| ≤ Cf) → (∀ e, sn (rG β (two (Hm L μ))) (We f d e) ≤ 102 * sn ρ (V e) + 100 * Cf) → chiF β (two (Hm L μ)) (Fe f d) ≤ 500000 * Cf^2 * (1 + g) * (2 * Nn L) := fun f d hf hw => by
    refine (chi_pure f d hβ hf).trans ?_
    have : ∀ e, (HI.gib β (two (Hm L μ)) (We f d e * We f d e)).re ≤ 21000 * sn ρ (V e)^2 + 20000 * Cf^2 := fun e => by
      have q := sn_sq st2 (We f d e); rw [show (We f d e)ᴴ = _ from We_h f d e] at q; rw [gib_rG, ← q]
      have := pow_le_pow_left₀ (sn_nn _) (hw e) 2; nlinarith [sq_nonneg (sn ρ (V e) - Cf)]
    have s := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => this e
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, vs, Finset.sum_const, nsmul_eq_mul, cardLk] at s
    have : Nn L * g ≤ Cf^2 * (Nn L * g) := le_mul_of_one_le_left (by positivity) C2
    have : 0 ≤ Cf^2 * (Nn L * g) := by positivity
    have : 0 ≤ Cf^2 * Nn L := by positivity
    nlinarith
  have x1 := chi f1 d1 (fun e x => (Complex.abs_re_le_norm _).trans (fk_le h p e x)) w1
  have x2 := chi f2 d2 (fun e x => (Complex.abs_im_le_norm _).trans (fk_le h p e x)) w2
  have E0 : 0 ≤ E := by
    have a1 := (H_2_2_proof _ (two (Hm L μ)) U β hY hβ).1
    have d0 : 0 ≤ dG β (two (Hm L μ)) Uᴴ := by unfold dG; rw [gib_rG]; exact ex_sq_nn st2 _
    have d0' : 0 ≤ dG β (two (Hm L μ)) U := by unfold dG; rw [gib_rG]; exact ex_sq_nn st2 _
    have e1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have : dG β (two (Hm L μ)) Uᴴ / (Real.exp 1 * β) ≤ dG β (two (Hm L μ)) Uᴴ / β := div_le_div_of_nonneg_left d0 hβ (le_mul_of_one_le_left hβ.le e1)
    have : 0 ≤ dG β (two (Hm L μ)) U / β := by positivity
    rw [hE, add_div]; linarith
  have y1 := (H_2_3_proof _ (two (Hm L μ)) U (Fe f1 d1) β hY (Fe_h f1 d1) hβ).trans (mul_le_mul_of_nonneg_right x1 E0)
  have y2 := (H_2_3_proof _ (two (Hm L μ)) U (Fe f2 d2) β hY (Fe_h f2 d2) hβ).trans (mul_le_mul_of_nonneg_right x2 E0)
  have z := congrArg norm key
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg N0.le] at z
  have z1 := norm_add_le (HI.gib β (two (Hm L μ)) (Uᴴ * Fe f1 d1)) (Complex.I * HI.gib β (two (Hm L μ)) (Uᴴ * Fe f2 d2))
  rw [z, norm_mul, Complex.norm_I, one_mul] at z1
  have z2 := pow_le_pow_left₀ (by positivity) z1 2
  have z3 : (Nn L)^2 * ‖Tn ρ ν lm p A‖^2 ≤ 4 * (500000 * Cf^2 * (1 + g) * (2 * Nn L) * E) := by
    rw [mul_pow] at z2
    nlinarith [sq_nonneg (‖HI.gib β (two (Hm L μ)) (Uᴴ * Fe f1 d1)‖ - ‖HI.gib β (two (Hm L μ)) (Uᴴ * Fe f2 d2)‖)]
  have z4 : Nn L * (Nn L * ‖Tn ρ ν lm p A‖^2) ≤ Nn L * (4000000 * Cf^2 * (1 + g) * E) := by linarith
  have := le_of_mul_le_mul_left z4 N0
  exact this
end S
end FH.HX.Pm
#print axioms FH.HX.Pm.field_ineq
