/-
FH.HX_TB: Gibbs states as density matrices (`rG`), the Gibbs variational principle, the trial inequality of Step 5 of H.15 (`trial`), and the
seminorm `sn ρ A = ‖A ρ^{1/2}‖`.
-/
import FH.HX_SB

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section G
variable {n : Type} [Fintype n] [DecidableEq n]
/-- the Gibbs state -/
def rG (β : ℝ) (H : Matrix n n ℂ) : Matrix n n ℂ := (pf β H : ℂ)⁻¹ • gexp β H
lemma gib_rG (β : ℝ) (H O : Matrix n n ℂ) : HI.gib β H O = ex (rG β H) O := by
  unfold HI.gib rG ex; rw [smul_mul_assoc, trace_smul, smul_eq_mul, div_eq_inv_mul]
lemma ev_fcal {H : Matrix n n ℂ} (hH : Herm H) (f : ℝ → ℝ) (v : Vec n) : (ev v (HI.fcal H fun x => (f x : ℂ))).re = ∑ i, f (eE H hH i) * ‖(Inner.inner ℂ (eV H hH i) v : ℂ)‖^2 := by
  set w : Vec n := act (eU H hH)ᴴ v with hw
  have hwi : ∀ i, w i = Inner.inner ℂ (eV H hH i) v := by
    intro i; rw [hw, act_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_apply, eV_apply, RCLike.inner_apply]; rw [mul_comm]; rfl
  have h1 : ev v (HI.fcal H fun x => (f x : ℂ)) = Inner.inner ℂ w (act (diagonal fun i => (f (eE H hH i) : ℂ)) w) := by
    rw [ev, fcal_def hH, act_mul, act_mul, ← inner_act]
  rw [h1, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_apply]
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, RCLike.inner_apply, ← hwi]
  rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
lemma gexp_h {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : Herm (gexp β H) := by
  unfold gexp Herm; rw [fcal_star hH]; congr 1; funext x; exact Complex.conj_ofReal _
lemma rG_state [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) : IsState (rG β H) := by
  have Z := pf_pos hH β
  have e : (pf β H : ℂ)⁻¹ = ((pf β H)⁻¹ : ℝ) := by push_cast; rfl
  refine ⟨?_, fun v => ?_, ?_⟩
  · unfold rG; rw [e]; exact (gexp_h hH β).rsmul _
  · unfold rG; rw [e, ev_smul, Complex.re_ofReal_mul]
    refine mul_nonneg (inv_pos.mpr Z).le ?_
    unfold gexp; rw [ev_fcal hH]; exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · unfold rG; rw [trace_smul, trace_gexp hH, smul_eq_mul, inv_mul_cancel₀]; exact_mod_cast Z.ne'
lemma rG_comm {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) {A : Matrix n n ℂ} (h : A * H = H * A) : A * rG β H = rG β H * A := by
  unfold rG gexp; rw [mul_smul_comm, smul_mul_assoc]; congr 1; exact (fcal_comm hH _ (B := A) h.symm).symm
/-- Jensen for a unit vector -/
lemma ev_gexp_ge {H : Matrix n n ℂ} (hH : Herm H) (β : ℝ) {v : Vec n} (h1 : ‖v‖ = 1) : Real.exp (-β * (ev v H).re) ≤ (ev v (gexp β H)).re := by
  obtain ⟨e1, e2⟩ := form_eq H hH v
  unfold gexp; rw [ev_fcal hH, e1]
  have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun i => ‖(Inner.inner ℂ (eV H hH i) v : ℂ)‖^2) (p := fun i => -β * eE H hH i) (fun i _ => sq_nonneg _) (by rw [← e2, h1, one_pow]) fun i _ => Set.mem_univ _
  simp only [smul_eq_mul] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
lemma ex_eig {σ : Matrix n n ℂ} (hs : Herm σ) (A : Matrix n n ℂ) : ex σ A = ∑ i, (eE σ hs i : ℂ) * ev (eV σ hs i) A := by
  have : ex σ A = ((eU σ hs)ᴴ * A * eU σ hs * diagonal fun i => (eE σ hs i : ℂ)).trace := by
    unfold ex; nth_rewrite 1 [eU_spec σ hs]
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [this, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, mul_comm]; congr 1
  rw [mul_assoc, mul_apply, ev, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, RCLike.inner_apply, act_apply, mul_apply, mul_comm]; rfl
/-- **Gibbs variational principle** -/
theorem gib_var {H σ : Matrix n n ℂ} (hH : Herm H) (hσ : IsState σ) {β : ℝ} (hβ : 0 < β) : -(β⁻¹ * Real.log (pf β H)) ≤ freeE β H σ := by
  have hs := hσ.herm
  haveI : Nonempty n := by
    by_contra hn; rw [not_nonempty_iff] at hn; have := hσ.tr; simp [Matrix.trace] at this
  have Z := pf_pos hH β
  set l := eE σ hs with hl
  set k := fun i => (ev (eV σ hs i) H).re with hk
  have l0 : ∀ i, 0 ≤ l i := fun i => by
    have := hσ.pos (eV σ hs i); rw [ev, eV_eig, inner_smul_right, eV_inner, if_pos rfl, mul_one, Complex.ofReal_re] at this; exact this
  have l1 : ∑ i, l i = 1 := by
    have := ex_eig hs 1; unfold ex at this; rw [mul_one, hσ.tr] at this
    have h : ∀ i, ev (eV σ hs i) (1 : Matrix n n ℂ) = 1 := fun i => by rw [ev, act_one, eV_inner, if_pos rfl]
    simp only [h, mul_one] at this; exact_mod_cast this.symm
  have ek : (ex σ H).re = ∑ i, l i * k i := by
    rw [ex_eig hs, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul _ _
  have es : (HI.fcal σ (fun x => ((x * Real.log x : ℝ) : ℂ))).trace.re = ∑ i, l i * Real.log (l i) := by
    rw [trace_fcal hs, Complex.re_sum]; rfl
  have zs : ∑ i, Real.exp (-β * k i) ≤ pf β H := by
    have e : pf β H = ∑ i, (ev (eV σ hs i) (gexp β H)).re := by
      have a : (gexp β H).trace = ((eU σ hs)ᴴ * gexp β H * eU σ hs).trace := by rw [trace_mul_comm, ← mul_assoc, eU_mul, one_mul]
      unfold pf; rw [a, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      rw [diag_apply, mul_assoc, mul_apply, ev, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [conjTranspose_apply, RCLike.inner_apply, act_apply, mul_apply, mul_comm]; rfl
    rw [e]; exact Finset.sum_le_sum fun i _ => ev_gexp_ge hH β (eV_norm σ hs i)
  have t : ∀ i, l i * (-β * k i - Real.log (pf β H) - Real.log (l i)) ≤ Real.exp (-β * k i) / pf β H - l i := fun i => by
    rcases (l0 i).eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have := Real.log_le_sub_one_of_pos (div_pos (div_pos (Real.exp_pos (-β * k i)) Z) h)
      rw [Real.log_div (div_pos (Real.exp_pos _) Z).ne' h.ne', Real.log_div (Real.exp_pos _).ne' Z.ne', Real.log_exp] at this
      have := mul_le_mul_of_nonneg_left this h.le
      refine this.trans (le_of_eq ?_); field_simp
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => t i
  rw [Finset.sum_sub_distrib, l1, ← Finset.sum_div] at s
  have s1 : (∑ i, Real.exp (-β * k i)) / pf β H ≤ 1 := by rw [div_le_one Z]; exact zs
  have e : ∑ i, l i * (-β * k i - Real.log (pf β H) - Real.log (l i)) = -β * ∑ i, l i * k i - Real.log (pf β H) - ∑ i, l i * Real.log (l i) := by
    calc _ = ∑ i, (-β * (l i * k i) - l i * Real.log (pf β H) - l i * Real.log (l i)) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, l1, one_mul]
  rw [e] at s
  unfold freeE; rw [ek, es]
  have : 0 ≤ β⁻¹ * (β * ∑ i, l i * k i + Real.log (pf β H) + ∑ i, l i * Real.log (l i)) := mul_nonneg (inv_pos.mpr hβ).le (by linarith)
  have q : β⁻¹ * (β * ∑ i, l i * k i + Real.log (pf β H) + ∑ i, l i * Real.log (l i)) = ∑ i, l i * k i + β⁻¹ * Real.log (pf β H) + β⁻¹ * ∑ i, l i * Real.log (l i) := by field_simp
  linarith
lemma freeE_rG [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) {β : ℝ} (hβ : 0 < β) : freeE β H (rG β H) = -(β⁻¹ * Real.log (pf β H)) := by
  have Z := pf_pos hH β
  have e : rG β H = eU H hH * diagonal (fun i => ((gw β H hH i : ℝ):ℂ)) * (eU H hH)ᴴ := by
    unfold rG gexp; rw [fcal_def hH, ← smul_mul_assoc, ← mul_smul_comm]; congr 2
    ext i j; by_cases h : i = j
    · subst h; simp [gw, div_eq_inv_mul]
    · simp [h]
  have hs := (rG_state hH β).herm
  have c : HI.fcal (rG β H) (fun x => ((x * Real.log x : ℝ) : ℂ)) = eU H hH * diagonal (fun i => ((gw β H hH i * Real.log (gw β H hH i) : ℝ):ℂ)) * (eU H hH)ᴴ := by
    have := cj_fcal (U := eU H hH) (eU_mul H hH) (eU_mul' H hH) (diagonal fun i => ((gw β H hH i : ℝ):ℂ)) (fun x => ((x * Real.log x : ℝ):ℂ)); rw [fcal_diag] at this; unfold cj at this; rw [← e] at this; exact this.symm
  have g1 : ∑ i, gw β H hH i = 1 := by
    have := (rG_state hH β).tr; rw [e, trace_mul_comm, ← mul_assoc, eU_mul', one_mul, trace_diagonal] at this; exact_mod_cast this
  unfold freeE; rw [c, trace_mul_comm, ← mul_assoc, eU_mul', one_mul, trace_diagonal, ← gib_rG, gib_eq hH, rot_H hH]
  simp only [diagonal_apply_eq]
  rw [Complex.re_sum, Complex.re_sum]
  have a : ∀ i, (((gw β H hH i : ℝ):ℂ) * ((eE H hH i : ℝ):ℂ)).re = gw β H hH i * eE H hH i := fun i => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [a, Complex.ofReal_re]
  have l : ∀ i, Real.log (gw β H hH i) = -β * eE H hH i - Real.log (pf β H) := fun i => by
    unfold gw; rw [Real.log_div (Real.exp_pos _).ne' Z.ne', Real.log_exp]
  simp only [l]
  have q : ∑ i, gw β H hH i * (-β * eE H hH i - Real.log (pf β H)) = -β * ∑ i, gw β H hH i * eE H hH i - Real.log (pf β H) := by
    calc _ = ∑ i, (-β * (gw β H hH i * eE H hH i) - gw β H hH i * Real.log (pf β H)) := Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, g1, one_mul]
  rw [q]; field_simp; ring
lemma st_conj {ρ : Matrix n n ℂ} (h : IsState ρ) (G : Matrix n n ℂ) (hd : 0 < (ex ρ (Gᴴ * G)).re) : IsState ((((ex ρ (Gᴴ * G)).re)⁻¹ : ℂ) • (G * ρ * Gᴴ)) := by
  have e : (((ex ρ (Gᴴ * G)).re)⁻¹ : ℂ) = (((ex ρ (Gᴴ * G)).re)⁻¹ : ℝ) := by push_cast; rfl
  have im : (ex ρ (Gᴴ * G)).im = 0 := ex_real h.herm (by unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose])
  refine ⟨?_, fun v => ?_, ?_⟩
  · rw [e]; exact (h.herm.conj G).rsmul _
  · rw [e, ev_smul, Complex.re_ofReal_mul]; refine mul_nonneg (inv_pos.mpr hd).le ?_
    have : ev v (G * ρ * Gᴴ) = ev (act Gᴴ v) ρ := by unfold ev; rw [mul_assoc, act_mul, act_mul, inner_act_left, conjTranspose_conjTranspose]
    rw [this]; exact h.pos _
  · rw [trace_smul, trace_mul_comm, ← mul_assoc, smul_eq_mul]
    have : (Gᴴ * G * ρ).trace = ((ex ρ (Gᴴ * G)).re : ℂ) := by
      rw [trace_mul_comm]; exact Complex.ext (by simp [ex]) (by rw [Complex.ofReal_im]; exact im)
    rw [this, inv_mul_cancel₀]; exact_mod_cast hd.ne'
/-- the free energy of the filtered state -/
theorem trial0 [Nonempty n] {K G : Matrix n n ℂ} {β : ℝ} (hK : Herm K) (hβ : 0 < β) (hd : 0 < dG β K G) :
    freeE β K ((((ex (rG β K) (Gᴴ * G)).re)⁻¹ : ℂ) • (G * rG β K * Gᴴ)) ≤ -(β⁻¹ * Real.log (pf β K)) + EG β K G / dG β K G + β⁻¹ * Real.log ((opN G)^2 / dG β K G) := by
  have hG : G ≠ 0 := by rintro rfl; unfold dG at hd; rw [mul_zero, gib_rG] at hd; unfold ex at hd; simp at hd
  have := H_2_4_proof n K G β hK hβ hG
  rw [← freeE_rG hK hβ]
  have e : (ex (rG β K) (Gᴴ * G)).re = dG β K G := by unfold dG; rw [gib_rG]
  rw [e]; unfold rG at *; linarith
/-- **the trial inequality** of Step 5: `Z(K - hJ) ≤ e^{βa} Z(K)` -/
theorem trial [Nonempty n] {K J G : Matrix n n ℂ} {β h a : ℝ} (hK : Herm K) (hJ : Herm J) (hβ : 0 < β) (hd : 0 < dG β K G)
    (hz : pf β (K - (h:ℂ) • J) ≤ Real.exp (β * a) * pf β K) :
    h * (HI.gib β K (Gᴴ * J * G)).re ≤ dG β K G * (a + β⁻¹ * Real.log ((opN G)^2 / dG β K G)) + EG β K G := by
  have t := trial0 hK hβ hd
  have e : (ex (rG β K) (Gᴴ * G)).re = dG β K G := by unfold dG; rw [gib_rG]
  have hK' : Herm (K - (h:ℂ) • J) := hK.sub (hJ.rsmul h)
  have st := st_conj (rG_state hK β) G (by rw [e]; exact hd)
  have v := gib_var hK' st hβ
  set σ := (((ex (rG β K) (Gᴴ * G)).re)⁻¹ : ℂ) • (G * rG β K * Gᴴ) with hσ
  have f : freeE β (K - (h:ℂ) • J) σ = freeE β K σ - h * (ex σ J).re := by
    unfold freeE; rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul]; ring
  have j : (ex σ J).re = (HI.gib β K (Gᴴ * J * G)).re / dG β K G := by
    have : ex σ J = (((dG β K G)⁻¹ : ℝ):ℂ) * HI.gib β K (Gᴴ * J * G) := by
      rw [hσ, e, ex_smull, gib_rG]; push_cast; congr 1
      unfold ex; rw [mul_assoc G, mul_assoc G, trace_mul_comm G]; simp only [mul_assoc]
    rw [this, Complex.re_ofReal_mul, div_eq_inv_mul]
  have Z := pf_pos hK β; have Z' := pf_pos hK' β
  have l : Real.log (pf β (K - (h:ℂ) • J)) ≤ β * a + Real.log (pf β K) := by
    have := Real.log_le_log Z' hz; rwa [Real.log_mul (Real.exp_pos _).ne' Z.ne', Real.log_exp] at this
  have l' : β⁻¹ * Real.log (pf β (K - (h:ℂ) • J)) ≤ a + β⁻¹ * Real.log (pf β K) := by
    have := mul_le_mul_of_nonneg_left l (inv_pos.mpr hβ).le
    refine this.trans (le_of_eq ?_); field_simp
  rw [f, j] at v
  have r : h * ((HI.gib β K (Gᴴ * J * G)).re / dG β K G) ≤ a + EG β K G / dG β K G + β⁻¹ * Real.log ((opN G)^2 / dG β K G) := by linarith
  have := mul_le_mul_of_nonneg_left r hd.le
  calc _ = dG β K G * (h * ((HI.gib β K (Gᴴ * J * G)).re / dG β K G)) := by field_simp
    _ ≤ _ := this
    _ = _ := by field_simp; ring
end G

/-! ## The seminorm of a state -/
section sn
variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
def sn (ρ A : Matrix n n ℂ) : ℝ := Real.sqrt (ex ρ (Aᴴ * A)).re
lemma sn_nn (A : Matrix n n ℂ) : 0 ≤ sn ρ A := Real.sqrt_nonneg _
lemma sn_sq (h : IsState ρ) (A : Matrix n n ℂ) : sn ρ A ^ 2 = (ex ρ (Aᴴ * A)).re := Real.sq_sqrt (ex_sq_nn h A)
lemma sn_cs (h : IsState ρ) (A B : Matrix n n ℂ) : ‖ex ρ (Aᴴ * B)‖ ≤ sn ρ A * sn ρ B := by
  have k : ∀ s > 0, 2 * ‖ex ρ (Aᴴ * B)‖ ≤ s * sn ρ A ^ 2 + sn ρ B ^ 2 / s := fun s hs => by rw [sn_sq h, sn_sq h]; exact cs2 h A B hs
  have a0 := sn_nn (ρ := ρ) A; have b0 := sn_nn (ρ := ρ) B
  by_contra hc; push_neg at hc
  set e := (‖ex ρ (Aᴴ * B)‖ - sn ρ A * sn ρ B) with he
  have e0 : 0 < e := by linarith
  -- take `s = (b + δ)/(a + δ)`
  obtain ⟨δ, d0, d1⟩ : ∃ δ > 0, δ * (sn ρ A + sn ρ B + 1) < e := ⟨e / (2 * (sn ρ A + sn ρ B + 1)), by positivity, by
    have p : 0 < sn ρ A + sn ρ B + 1 := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  have := k ((sn ρ B + δ) / (sn ρ A + δ)) (by positivity)
  have a1 : (sn ρ B + δ) / (sn ρ A + δ) * sn ρ A ^ 2 ≤ (sn ρ B + δ) * sn ρ A := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (add_nonneg b0 d0.le) (mul_nonneg a0 d0.le)]
  have b1 : sn ρ B ^ 2 / ((sn ρ B + δ) / (sn ρ A + δ)) ≤ (sn ρ A + δ) * sn ρ B := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (add_nonneg a0 d0.le) (mul_nonneg b0 d0.le)]
  nlinarith
lemma sn_smul (h : IsState ρ) (z : ℂ) (A : Matrix n n ℂ) : sn ρ (z • A) = ‖z‖ * sn ρ A := by
  have : sn ρ (z • A) ^ 2 = (‖z‖ * sn ρ A)^2 := by
    rw [sn_sq h, mul_pow, sn_sq h, conjTranspose_smul, smul_mul_smul_comm, ex_smul', Complex.star_def, mul_comm (conj z), Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  exact (pow_left_inj₀ (sn_nn _) (mul_nonneg (norm_nonneg _) (sn_nn _)) two_ne_zero).mp this
lemma sn_add (h : IsState ρ) (A B : Matrix n n ℂ) : sn ρ (A + B) ≤ sn ρ A + sn ρ B := by
  refine le_of_sq_le_sq ?_ (add_nonneg (sn_nn _) (sn_nn _))
  rw [sn_sq h, conjTranspose_add, add_mul, mul_add, mul_add, ex_add', ex_add', ex_add', Complex.add_re, Complex.add_re, Complex.add_re, ← sn_sq h, ← sn_sq h]
  have a := (Complex.re_le_norm _).trans (sn_cs h A B); have b := (Complex.re_le_norm _).trans (sn_cs h B A)
  nlinarith
lemma sn_neg (h : IsState ρ) (A : Matrix n n ℂ) : sn ρ (-A) = sn ρ A := by have := sn_smul h (-1) A; simpa using this
lemma sn_sub (h : IsState ρ) (A B : Matrix n n ℂ) : sn ρ (A - B) ≤ sn ρ A + sn ρ B := by rw [sub_eq_add_neg, ← sn_neg h B]; exact sn_add h _ _
lemma sn_sum {ι : Type*} (h : IsState ρ) (s : Finset ι) (A : ι → Matrix n n ℂ) : sn ρ (∑ i ∈ s, A i) ≤ ∑ i ∈ s, sn ρ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sn, ex]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (sn_add h _ _).trans (by linarith)
lemma sn_mul (h : IsState ρ) (M A : Matrix n n ℂ) : sn ρ (M * A) ≤ opN M * sn ρ A := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (opN_nonneg _) (sn_nn _))
  rw [sn_sq h, mul_pow, sn_sq h]
  have := ex_nonneg h (A := ((opN M ^ 2 : ℝ) : ℂ) • (Aᴴ * A) - (M * A)ᴴ * (M * A)) fun v => by
    have e : ev v (((opN M ^ 2 : ℝ) : ℂ) • (Aᴴ * A) - (M * A)ᴴ * (M * A)) = ((opN M ^ 2 : ℝ) : ℂ) * ev v (Aᴴ * A) - ev v ((M * A)ᴴ * (M * A)) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, ev_self, ev_self, act_mul, ← mul_pow]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (norm_act_le M _) 2)
  rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul] at this; linarith
lemma sn_one (h : IsState ρ) : sn ρ 1 = 1 := by unfold sn; rw [conjTranspose_one, one_mul, ex_one h]; simp
lemma sn_le (h : IsState ρ) (A : Matrix n n ℂ) : sn ρ A ≤ opN A := by have := sn_mul h A 1; rwa [mul_one, sn_one h, mul_one] at this
/-- three factors: `|ρ(A† M B)| ≤ ‖M‖ ‖A‖_ρ ‖B‖_ρ` -/
lemma sn_cs3 (h : IsState ρ) (A M B : Matrix n n ℂ) : ‖ex ρ (Aᴴ * M * B)‖ ≤ opN M * (sn ρ A * sn ρ B) := by
  rw [mul_assoc]; refine (sn_cs h _ _).trans ?_
  have := mul_le_mul_of_nonneg_left (sn_mul h M B) (sn_nn (ρ := ρ) A)
  linarith
end sn
end FH.HX
#print axioms FH.HX.trial
#print axioms FH.HX.sn_cs3
