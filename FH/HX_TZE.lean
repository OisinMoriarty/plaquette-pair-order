/-
FH.HX_TZE: Theorem G.4 on the square torus of side `≥ L_X` ((G5) with the last term `-C`), sector by sector: `torus_LB`.
-/
import FH.HX_TZD
import FH.HX_SB

open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section G
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
def wZ (w q : n → ℝ) (β μ : ℝ) : ℝ := ∑ s, w s * Real.exp (β * μ * q s)
def wM (w q : n → ℝ) (β μ : ℝ) : ℝ := (∑ s, w s * Real.exp (β * μ * q s) * q s) / ∑ s, w s * Real.exp (β * μ * q s)
def wV (w q : n → ℝ) (β μ : ℝ) : ℝ := (∑ s, w s * Real.exp (β * μ * q s) * (q s * q s)) / (∑ s, w s * Real.exp (β * μ * q s)) - (wM w q β μ)^2
/-- second order upper bound of the pressure -/
lemma quad_up {w q : n → ℝ} (hw : ∀ s, 0 < w s) {β v V : ℝ} (hβ : 0 < β) (hV : ∀ t, 0 ≤ t → t ≤ 1 → wV w q β (t * v) ≤ V) :
    β⁻¹ * Real.log (wZ w q β v) ≤ β⁻¹ * Real.log (wZ w q β 0) + wM w q β 0 * v + β * V * v^2 := by
  have Z0 : ∀ μ, 0 < wZ w q β μ := fun μ => Finset.sum_pos (fun s _ => mul_pos (hw s) (Real.exp_pos _)) Finset.univ_nonempty
  have dF : ∀ μ, HasDerivAt (fun μ => β⁻¹ * Real.log (wZ w q β μ)) (wM w q β μ) μ := fun μ => by
    have e : ∀ s, HasDerivAt (fun μ : ℝ => w s * Real.exp (β * μ * q s)) (w s * Real.exp (β * μ * q s) * (β * q s)) μ := fun s => by
      have a : HasDerivAt (fun μ : ℝ => β * μ * q s) (β * q s) μ := by simpa using ((hasDerivAt_id μ).const_mul β).mul_const (q s)
      have := (a.exp).const_mul (w s); rwa [← mul_assoc] at this
    have d1 : HasDerivAt (wZ w q β) (β * ∑ s, w s * Real.exp (β * μ * q s) * q s) μ := by
      have := HasDerivAt.sum (u := Finset.univ) fun s _ => e s
      convert this using 1
      · funext x; unfold wZ; simp
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    convert (d1.log (Z0 μ).ne').const_mul β⁻¹ using 1
    unfold wM; have := (Z0 μ).ne'; unfold wZ at this ⊢; field_simp
  have l : ∀ t, HasDerivAt (fun t : ℝ => t * v) v t := fun t => by simpa using (hasDerivAt_id t).mul_const v
  have d1 : ∀ t, HasDerivAt (fun t : ℝ => β⁻¹ * Real.log (wZ w q β (t * v))) (wM w q β (t * v) * v) t := fun t => HasDerivAt.comp (h₂ := fun μ => β⁻¹ * Real.log (wZ w q β μ)) t (dF (t * v)) (l t)
  have d2 : ∀ t, HasDerivAt (fun t : ℝ => wM w q β (t * v)) (β * wV w q β (t * v) * v) t := fun t => HasDerivAt.comp (h₂ := wM w q β) t (mean_der w q hw β (t * v)) (l t)
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope _ _ one_pos (fun t _ => (d1 t).continuousAt.continuousWithinAt) (fun t _ => d1 t)
  obtain ⟨d, hd, e'⟩ := exists_hasDerivAt_eq_slope _ _ hc.1 (fun t _ => (d2 t).continuousAt.continuousWithinAt) (fun t _ => d2 t)
  simp only [one_mul, zero_mul, sub_zero, div_one] at e e'
  have k := hV d hd.1.le (hd.2.le.trans hc.2.le)
  rw [eq_div_iff hc.1.ne'] at e'
  have m : wM w q β (c * v) * v = wM w q β 0 * v + c * (β * wV w q β (d * v) * v^2) := by
    have : wM w q β (c * v) = wM w q β 0 + β * wV w q β (d * v) * v * c := by linarith
    rw [this]; ring
  have V0 : 0 ≤ wV w q β (d * v) := by
    have z := Z0 (d * v); unfold wZ at z
    unfold wV wM; rw [div_pow, sub_nonneg, div_le_div_iff₀ (pow_pos z 2) z]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s => Real.sqrt (w s * Real.exp (β * (d*v) * q s))) (fun s => Real.sqrt (w s * Real.exp (β * (d*v) * q s)) * q s)
    have p : ∀ s, 0 ≤ w s * Real.exp (β * (d*v) * q s) := fun s => (mul_pos (hw s) (Real.exp_pos _)).le
    have a1 : ∀ s, Real.sqrt (w s * Real.exp (β * (d*v) * q s)) * (Real.sqrt (w s * Real.exp (β * (d*v) * q s)) * q s) = w s * Real.exp (β * (d*v) * q s) * q s := fun s => by rw [← mul_assoc, Real.mul_self_sqrt (p s)]
    have a2 : ∀ s, (Real.sqrt (w s * Real.exp (β * (d*v) * q s)))^2 = w s * Real.exp (β * (d*v) * q s) := fun s => Real.sq_sqrt (p s)
    have a3 : ∀ s, (Real.sqrt (w s * Real.exp (β * (d*v) * q s)) * q s)^2 = w s * Real.exp (β * (d*v) * q s) * (q s * q s) := fun s => by rw [mul_pow, a2]; ring
    simp only [a1, a2, a3] at cs
    set z' := ∑ s, w s * Real.exp (β * (d*v) * q s)
    calc _ ≤ (z' * ∑ s, w s * Real.exp (β * (d*v) * q s) * (q s * q s)) * z' := mul_le_mul_of_nonneg_right cs z.le
      _ = _ := by ring
  have r : c * (β * wV w q β (d * v) * v^2) ≤ β * V * v^2 := by
    have a : β * wV w q β (d * v) * v^2 ≤ β * V * v^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k hβ.le) (sq_nonneg v)
    have b : 0 ≤ β * wV w q β (d * v) * v^2 := by positivity
    exact (mul_le_of_le_one_left b hc.2.le).trans a
  linarith
end G

section S
variable {L : ℕ} [NeZero L] {β μ : ℝ}
/-- the variance of the charge -/
lemma var_eq {C : ℝ} (hv : (Nn L)^2 * sn (rG β (Hm L μ)) (nt (ex (rG β (Hm L μ)) (nq 0)).re 0) ^ 2 ≤ C) :
    (HI.gib β (Hm L μ) (nS L * nS L)).re - (HI.gib β (Hm L μ) (nS L)).re ^ 2 ≤ C := by
  have N0 := Nn_pos (L := L)
  have st := rG_state (Hm_h (L := L) μ) β
  rw [gib_rG, gib_rG]
  set ρ := rG β (Hm L μ) with hρ
  set x := (ex ρ (nS L)).re with hx
  have e : nS L + (-(x:ℂ)) • 1 = (Nn L : ℂ) • nt (ex ρ (nq 0)).re 0 := by
    have : (Nn L : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
    have xe : (x:ℂ) = (Nn L : ℂ) * ((ex ρ (nq 0)).re : ℂ) := by
      rw [nq0, ex_smul', show ((Nn L)⁻¹ : ℂ) = (((Nn L)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, ← hx]; push_cast; field_simp
    unfold nt; rw [if_pos rfl, smul_sub, smul_smul, ← xe, nq0, smul_smul, mul_inv_cancel₀ this, one_smul, neg_smul, sub_eq_add_neg]
  have Dh : (nS L + (-(x:ℂ)) • 1)ᴴ = nS L + (-(x:ℂ)) • 1 := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, show (nS L)ᴴ = nS L from nS_he, star_neg, Complex.star_def, Complex.conj_ofReal]
  have v : (Nn L)^2 * sn ρ (nt (ex ρ (nq 0)).re 0) ^ 2 = (ex ρ (nS L * nS L)).re - x^2 := by
    have k : (Nn L)^2 * sn ρ (nt (ex ρ (nq 0)).re 0) ^ 2 = sn ρ (nS L + (-(x:ℂ)) • 1) ^ 2 := by rw [e, sn_smul st, mul_pow, Complex.norm_real, Real.norm_of_nonneg N0.le]
    rw [k, sn_sq st, Dh]
    have m : (nS L + (-(x:ℂ)) • 1) * (nS L + (-(x:ℂ)) • 1) = nS L * nS L + ((-(2*x) : ℝ):ℂ) • nS L + ((x^2 : ℝ):ℂ) • 1 := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; push_cast; module
    have o : ex ρ (1 : SOp L) = 1 := by unfold ex; rw [mul_one, st.tr]
    rw [m, ex_add', ex_add', ex_smul', ex_smul', o, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← hx, Complex.one_re]; ring
  rw [← v]; exact hv
/-- half filling at zero slope -/
lemma mean_half (h2 : 2 ≤ L) (β : ℝ) : (HI.gib β (HX L) (nS L)).re = Nn L / 2 := by
  let W : SOp L := (1 : SOp L).submatrix fE id
  have tw : ∀ A : SOp L, W * A = (A.submatrix fE fE) * W := fun A => by
    ext s t; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [W, submatrix_apply, id, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (fE s) (fun b _ hb => if_neg (Ne.symm hb)) (by simp), if_pos rfl,
      Finset.sum_eq_single (fE.symm t) (fun b _ hb => if_neg fun e => hb (by rw [← e, Equiv.symm_apply_apply])) (by simp), if_pos (Equiv.apply_symm_apply _ _), Equiv.apply_symm_apply]
  have sy : (fE.symm : Spin L ≃ Spin L) = fE := rfl
  have u2 : W * Wᴴ = 1 := by
    ext a b; rw [Matrix.mul_apply]; simp only [W, conjTranspose_apply, submatrix_apply, id, one_apply]
    rw [Finset.sum_eq_single (fE a) (fun c _ hc => by rw [if_neg (Ne.symm hc), zero_mul]) (by simp), if_pos rfl, one_mul]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg fun e => h (fE.injective e).symm]; simp
  have u1 : Wᴴ * W = 1 := mul_eq_one_comm.mp u2
  have hf : (HX L).submatrix fE fE = HX L := HX_fl h2
  have nf : (nS L).submatrix fE fE = ((Nn L : ℝ):ℂ) • 1 + (-1:ℂ) • nS L := by
    rw [nS_diag]; ext s t; rw [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases h : s = t
    · subst h; simp only [diagonal_apply_eq, one_apply_eq, smul_eq_mul]
      have b := occ_flip s
      have : ((occ (fE s) : ℝ)) + occ s = Nn L := by unfold Nn; have e' : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
                                                     unfold Nn at e'; rw [← e', ← b]; push_cast; rfl
      have : ((occ (fE s) : ℝ)) = Nn L - occ s := by linarith
      rw [this]; push_cast; ring
    · rw [diagonal_apply_ne _ fun e => h (fE.injective e), diagonal_apply_ne _ h, one_apply_ne h]; simp
  have g := gib_tw u1 u2 (A := HX L) (B := HX L) (X := nS L) (Y := (nS L).submatrix fE fE) HX_h HX_h (by rw [tw, hf]) (tw _) β
  rw [nf, gib_add, gib_smul, gib_smul, gib_one HX_h] at g
  have := congrArg Complex.re g
  rw [Complex.add_re, mul_one, Complex.ofReal_re, neg_one_mul, Complex.neg_re] at this; linarith
end S
/-- **(G5) on large square tori**, in each sector of the charge -/
theorem torus_LB : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ LX : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → LX ≤ L → ∀ (v : Vec (Spin L)) (y : ℝ), act (nS L) v = (y:ℂ) • v →
    (HI.gs (HX L) + c * (y - Nn L / 2)^2 / Nn L - C) * ‖v‖^2 ≤ (ev v (HX L)).re := by
  obtain ⟨μ1, m1, m1', C, hC, L1, H⟩ := H16p
  obtain ⟨c, hc⟩ : ∃ c, c = min μ1 (1 / (2 * (C + 1))) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; exact lt_min m1 (by positivity)
  have c1 : c ≤ μ1 := by rw [hc]; exact min_le_left _ _
  have c2 : C * c ≤ 1/2 := by
    have : c ≤ 1 / (2 * (C + 1)) := by rw [hc]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; nlinarith
  refine ⟨c/2, by positivity, by linarith, 1, one_pos, max L1 2, fun L _ ev' hL v y hv => ?_⟩
  have L2 : 2 ≤ L := (le_max_right _ _).trans hL
  have N0 := Nn_pos (L := L)
  by_cases v0 : v = 0
  · subst v0; simp [ev, act]
  have vp : 0 < ‖v‖^2 := by have := norm_pos_iff.mpr v0; positivity
  -- the charge is between 0 and N
  obtain ⟨s, hs⟩ : ∃ s, v s ≠ 0 := by by_contra h; push_neg at h; exact v0 (by ext s; exact h s)
  have yo : y = occ s := by
    have := congrArg (fun x : Vec (Spin L) => x s) hv; simp only [] at this
    rw [nS_diag, act_apply, Finset.sum_eq_single s (fun b _ hb => by rw [diagonal_apply_ne _ (Ne.symm hb), zero_mul]) (by simp), diagonal_apply_eq] at this
    exact (Complex.ofReal_injective (mul_right_cancel₀ hs this)).symm
  have y0 : 0 ≤ y := by rw [yo]; positivity
  have y1 : y ≤ Nn L := by
    have b := occ_flip s
    have e' : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
    rw [← e', ← b, yo]; push_cast; have h : (0:ℝ) ≤ occ (flipS s) := Nat.cast_nonneg _; linarith
  obtain ⟨z, hz⟩ : ∃ z, z = y - Nn L / 2 := ⟨_, rfl⟩
  have z1 : |z| ≤ Nn L / 2 := by rw [hz, abs_le]; constructor <;> linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = c * z / Nn L := ⟨_, rfl⟩
  have μb : |μ| ≤ μ1 := by
    rw [hμ, abs_div, abs_mul, abs_of_pos c0, abs_of_pos N0, div_le_iff₀ N0]; nlinarith [abs_nonneg z]
  -- the pressure
  set β := Nn L with hβ
  have hH : Herm (HX L) := HX_h
  have hcm : HX L * diagonal (fun s => (((occ s : ℝ)) : ℂ)) = diagonal (fun s => (((occ s : ℝ)) : ℂ)) * HX L := by have := HX_nS (L := L); rwa [nS_diag] at this
  set w := dw β (HX L) with hw
  have wp : ∀ s, 0 < w s := fun s => (gexp_diag hH β s).2
  set q : Spin L → ℝ := fun s => (occ s : ℝ) with hq
  have Hme : ∀ μ : ℝ, Hm L μ = HX L - (μ:ℂ) • diagonal fun s => (q s : ℂ) := fun μ => by unfold Hm; rw [nS_diag]
  have pz : ∀ μ : ℝ, pf β (Hm L μ) = wZ w q β μ := fun μ => by rw [Hme]; exact charge_pf hH q hcm β μ
  have pm : ∀ μ : ℝ, (HI.gib β (Hm L μ) (nS L)).re = wM w q β μ := fun μ => by rw [Hme, nS_diag]; exact charge_gib hH q hcm β μ q
  have pv : ∀ μ : ℝ, (HI.gib β (Hm L μ) (nS L * nS L)).re - (HI.gib β (Hm L μ) (nS L)).re ^ 2 = wV w q β μ := fun μ => by
    have : nS L * nS L = diagonal fun s => ((q s * q s : ℝ) : ℂ) := by rw [nS_diag, diagonal_mul_diagonal]; congr 1; funext s; push_cast; rfl
    unfold wV; rw [← pm, this]; congr 1; rw [Hme]; exact charge_gib hH q hcm β μ fun s => q s * q s
  have up := quad_up wp (q := q) (v := μ) (V := C) N0 (fun t t0 t1 => by
    rw [← pv]; refine var_eq (H L inferInstance ev' ((le_max_left _ _).trans hL) β (t * μ) ?_ le_rfl).2.2
    rw [abs_mul, abs_of_nonneg t0]; exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans μb)
  have h0 : Hm L 0 = HX L := by unfold Hm; simp
  have mh : wM w q β 0 = Nn L / 2 := by rw [← pm, h0]; exact mean_half L2 β
  rw [mh, ← pz, ← pz, h0] at up
  have lo1 := (pf_bd (Hm_h (L := L) μ) N0).1
  have hi1 := (pf_bd hH N0).2
  have lc : Real.log (Fintype.card (Spin L)) ≤ Nn L := by
    have e : Fintype.card (Spin L) = 2 ^ (Fintype.card (HI.Site L)) := by rw [Fintype.card_fun, Fintype.card_bool]
    have e' : ((Fintype.card (HI.Site L) : ℕ) : ℝ) = Nn L := by exact_mod_cast card_site (L := L)
    rw [e]; push_cast; rw [Real.log_pow, e']
    have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    exact mul_le_of_le_one_right N0.le (by linarith)
  have a1 : -(HI.gs (Hm L μ)) ≤ β⁻¹ * Real.log (pf β (Hm L μ)) := by
    rw [le_inv_mul_iff₀ N0]; linarith
  have a2 : β⁻¹ * Real.log (pf β (HX L)) ≤ 1 - HI.gs (HX L) := by
    rw [inv_mul_le_iff₀ N0]; linarith
  have key : HI.gs (HX L) - μ * (Nn L / 2) - Nn L * C * μ^2 - 1 ≤ HI.gs (Hm L μ) := by linarith
  have f := form_ge_gs (Hm L μ) v
  have g : (ev v (Hm L μ)).re = (ev v (HX L)).re - μ * y * ‖v‖^2 := by
    unfold Hm ev; rw [act_sub, act_smul, hv, inner_sub_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rw [mul_assoc]; congr 3; norm_cast
  rw [g] at f
  have k := mul_le_mul_of_nonneg_right key vp.le
  have m : c / 2 * z^2 / β ≤ μ * z - β * C * μ^2 := by
    have : μ * z - β * C * μ^2 - c / 2 * z^2 / β = c * z^2 / β * (1/2 - C * c) := by rw [hμ]; field_simp; ring
    have p : 0 ≤ c * z^2 / β * (1/2 - C * c) := mul_nonneg (by positivity) (by linarith)
    linarith
  have m' := mul_le_mul_of_nonneg_right m vp.le
  rw [← hz]
  have yz : y = z + Nn L / 2 := by rw [hz]; ring
  rw [yz] at f; linarith
end FH.HX.Pm
#print axioms FH.HX.Pm.torus_LB
