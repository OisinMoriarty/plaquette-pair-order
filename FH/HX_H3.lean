/-
FH.HX_H3: **Lemma H.3** proved for every good `D`: `H_3_proof`.
-/
import FH.HX_I1z
import FH.HX_H2
import FH.HR_I3
import FH.HX_Lo
import FH.HX_Walk

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

lemma g_pos {D : Local} (hD : D.Good) : 0 < D.g := by
  unfold Local.g Local.aStar
  have : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
  positivity
lemma q_nn {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {ω : FOp L} (st : IsState ω) (x : Site L) : 0 ≤ (ex ω (D.qF x)).re :=
  ex_nonneg st fun v => by rw [← proj_sq (qF_star _) (qF_sq hD _)]; positivity
lemma Q_ex {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {ω : FOp L} (st : IsState ω) (X : Finset (Site L)) : (ex ω (D.QX X)).re ≤ ∑ x ∈ X, (ex ω (D.qF x)).re := by
  have s2 := ex_nonneg st (A := ∑ x ∈ X, D.qF x - D.QX X) fun v => by
    have e1 : ev v (∑ x ∈ X, D.qF x - D.QX X) = ∑ x ∈ X, ev v (D.qF x) - ev v (D.QX X) := by
      unfold ev; rw [act_sub, inner_sub_right, act_sum, inner_sum]
    rw [e1, Complex.sub_re, Complex.re_sum, ← proj_sq (QX_herm D X) (QX_sq hD X)]; linarith [QX_le hD X v]
  rw [ex_sub', ex_sum', Complex.sub_re, Complex.re_sum] at s2; linarith
/-- incidence sum against site weights -/
lemma inc {L : ℕ} [NeZero L] {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) ≤ c) {r : Site L → ℝ} (hr : ∀ x, 0 ≤ r x) (j : ℕ) (hj : j ≤ 2) :
    ∑ i, ((Y i).card:ℝ)^j * w i * ∑ x ∈ Y i, r x ≤ c * ∑ x, r x := by
  calc _ ≤ ∑ i, ∑ x : Site L, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) * r x := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        simp only [ite_mul, zero_mul]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_le_sum fun x hx => ?_
        have h1 : (1:ℝ) ≤ (Y i).card := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hj) (hw i)) (hr x)
    _ = ∑ x : Site L, (∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0)) * r x := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ ∑ x : Site L, c * r x := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hr x)
    _ = _ := by rw [Finset.mul_sum]

set_option maxHeartbeats 2000000 in
/-- the two energy bounds in the proof of H.3 -/
theorem H3pre {D : Local} (hD : D.Good) {C1 ε1 : ℝ} (hC1 : 0 ≤ C1) (h1 : I_1z D C1 ε1) {ε : ℝ} (h0 : 0 < ε) (l1 : ε < ε1) (l0 : ε ≤ 1) (lg : ε ≤ D.g / (2 * (C1 + 3)))
    {L : ℕ} [nz : NeZero L] (hev : Even L) (hL4 : 4 ≤ L) {μ : ℝ} (hμ : |μ| ≤ 1) :
    gs (Hmu D L ε μ) ≤ eX L μ + Nn L * (C1 * ε) ∧
    ∀ ω : FOp L, IsState ω → D.g / (2 * ε^2) * ∑ x, (ex ω (D.qF x)).re + ((ex (fill D ω) (HX L)).re - μ * (ex (fill D ω) (nS L)).re) - Nn L * (C1 * ε) ≤ (ex ω (Hmu D L ε μ)).re := by
  have hg := g_pos hD
  have hN := Nn_pos (L := L)
  obtain ⟨a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := h1 ε h0 l1 L nz hev hL4 μ
  have hcard : ((Finset.univ : Finset (Site L)).card : ℝ) = Nn L := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
  have hsum : ∀ {k : ℕ} (Y : Fin k → Finset (Site L)) (w : Fin k → ℝ) (c : ℝ), (∀ i, 0 ≤ w i) →
      (∀ x, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) ≤ c) → ∑ i, ((Y i).card:ℝ) * w i ≤ Nn L * c := by
    intro k Y w c hw h
    calc _ ≤ ∑ i, ∑ x : Site L, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (Y i).card with h0 | h0
          · rw [h0]; simp
          · have h1 : (1:ℝ) ≤ (Y i).card := by exact_mod_cast h0
            have h2 : (1:ℝ) ≤ ((Y i).card:ℝ)^2 := by nlinarith
            have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Y i).card) (hw i)
            nlinarith
      _ = ∑ x : Site L, ∑ i, (if x ∈ Y i then ((Y i).card:ℝ)^2 * w i else 0) := Finset.sum_comm
      _ ≤ ∑ x : Site L, c := Finset.sum_le_sum fun x _ => h x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have sV : ∑ i, opN (VX i) ≤ Nn L * (C1 * ε) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum X' (fun i => opN (VX i)) _ (fun i => opN_nonneg _) bV)
    have : (1:ℝ) ≤ (X' i).card := by exact_mod_cast Finset.card_pos.mpr (pV i).2.2.2
    nlinarith [opN_nonneg (VX i)]
  have sD : ∑ i, ((X i).card:ℝ) * opN (DX i) ≤ Nn L * (C1 / ε) := hsum X (fun i => opN (DX i)) _ (fun i => opN_nonneg _) bD
  -- expectation of H in a state
  have exH : ∀ τ : FOp L, IsState τ → (ex τ (Hmu D L ε μ)).re = 0 + ∑ x, (ex τ (a x)).re + (ex τ (Exch D.bF)).re - μ * (ex τ (Qop L)).re
      + ∑ i, (ex τ (DX i)).re + ∑ i, (ex τ (VX i)).re := by
    intro τ hτ
    rw [e]; simp only [ex_add', ex_sub', ex_smul', ex_sum', ex_one hτ, Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re]
  have bV' : ∀ τ : FOp L, IsState τ → |∑ i, (ex τ (VX i)).re| ≤ Nn L * (C1 * ε) := by
    intro τ hτ
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans sV)
    have := ex_sand hτ (Q := 1) (A := VX i) conjTranspose_one (one_mul 1) (by rw [one_mul, mul_one])
    rwa [ex_one hτ, Complex.one_re, mul_one] at this
  -- upper bound on the minimum
  have up : gs (Hmu D L ε μ) ≤ 0 + eX L μ + Nn L * (C1 * ε) := by
    have hh : Herm (HX L - (μ:ℂ) • nS L) := by
      refine Herm.sub ?_ (Herm.rsmul (Herm.sum _ fun x => herm_self _) μ)
      unfold HX Exch
      have : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
      rw [this]; refine (Herm.rsmul (Herm.sum _ fun l => ?_) _).neg
      have := herm_symm ((bS L l.fst)ᴴ * bS L l.snd); rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
    obtain ⟨ψ, ψ1, ψ2⟩ := gs_att hh
    have n1 : ‖lft D ψ‖ = 1 := by rw [lft_norm hD, ψ1]
    have h := exH _ (vst_state n1)
    simp only [ex_vstv] at h
    have za : ∀ x, (ev (lft D ψ) (a x)).re = 0 := by
      intro x; rw [(pa x).2.2.2.1]; unfold ev; rw [act_mul, lft_q0 hD, act_zero, inner_zero_right]; rfl
    have zD : ∀ i, (ev (lft D ψ) (DX i)).re = 0 := by
      intro i; rw [(pD i).2.2.2]; unfold ev; rw [act_mul, lft_Q0 hD, act_zero, inner_zero_right]; rfl
    simp only [za, zD, Finset.sum_const_zero, add_zero] at h
    rw [lft_Exch hD, lft_Qop hD] at h
    have h2 : (ev ψ (HX L - (μ:ℂ) • nS L)).re = (ev ψ (HX L)).re - μ * (ev ψ (nS L)).re := by
      have : ev ψ (HX L - (μ:ℂ) • nS L) = ev ψ (HX L) - (μ:ℂ) * ev ψ (nS L) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
      rw [this, Complex.sub_re, Complex.re_ofReal_mul]
    rw [h2] at ψ2
    have h3 := bV' _ (vst_state n1); simp only [ex_vstv] at h3
    have h4 := gs_le (Hmu D L ε μ) _ n1
    rw [h] at h4
    have h5 : gs (HX L - (μ:ℂ) • nS L) = eX L μ := rfl
    rw [h5] at ψ2
    linarith [(abs_le.mp h3).2]
  refine ⟨by linarith, fun ω st => ?_⟩
  set R := ∑ x, (ex ω (D.qF x)).re with hR
  have R0 : 0 ≤ R := Finset.sum_nonneg fun x _ => q_nn hD st x
  obtain ⟨f1, -, -, f4, -, f6⟩ := I_2_proof hD L nz hev ω st
  have lowA : D.g / ε^2 * R ≤ ∑ x, (ex ω (a x)).re := by
    have : ∀ x, D.g / ε^2 * (ex ω (D.qF x)).re ≤ (ex ω (a x)).re := by
      intro x
      have := ex_nonneg st (A := a x - ((D.g / ε^2 : ℝ):ℂ) • D.qF x) fun v => by
        have e1 : ev v (a x - ((D.g / ε^2 : ℝ):ℂ) • D.qF x) = ev v (a x) - ((D.g / ε^2 : ℝ):ℂ) * ev v (D.qF x) := by unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]
        rw [e1, Complex.sub_re, Complex.re_ofReal_mul]; linarith [(pa x).2.2.2.2 v]
      rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul] at this; linarith
    calc _ = ∑ x : Site L, D.g / ε^2 * (ex ω (D.qF x)).re := by rw [hR, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun x _ => this x
  have lowD : |∑ i, (ex ω (DX i)).re| ≤ C1 / ε * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (inc X (fun i => opN (DX i)) _ (fun i => opN_nonneg _) bD (fun x => q_nn hD st x) 0 (by norm_num)))
    have s1 := ex_sand st (QX_herm D (X i)) (QX_sq hD (X i)) (pD i).2.2.2
    rw [pow_zero, one_mul]; exact s1.trans (mul_le_mul_of_nonneg_left (Q_ex hD st _) (opN_nonneg _))
  have hV := bV' ω st
  have hE := exH ω st
  have fc : |(ex (fill D ω) (nS L)).re - (ex ω (Qop L)).re| ≤ 3 * R := by
    have h := (Complex.abs_re_le_norm _).trans f6
    rwa [Complex.sub_re] at h
  have hmuq : |μ * ((ex (fill D ω) (nS L)).re - (ex ω (Qop L)).re)| ≤ 3 * R := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans fc
  have k3 : 3 + C1 / ε ≤ D.g / ε^2 / 2 := by
    rw [le_div_iff₀ (by positivity)] at lg
    rw [div_div, le_div_iff₀ (by positivity)]
    have : (3 + C1 / ε) * (ε^2 * 2) = 6 * ε^2 + 2 * C1 * ε := by field_simp; ring
    rw [this]; nlinarith
  have k4 := mul_le_mul_of_nonneg_right k3 R0
  have k5 : D.g / (2 * ε^2) * R = D.g / ε^2 * R - D.g / ε^2 / 2 * R := by field_simp; ring
  have a1 := (abs_le.mp lowD).1; have a2 := (abs_le.mp hV).1; have a3 := (abs_le.mp hmuq).1
  rw [f4, hE, k5]; rw [mul_sub] at a3; linarith

/-- `⟨H⟩_β - min H ≤ log(dim)/β` -/
lemma gib_exc {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} (hH : Herm H) {β : ℝ} (hβ : 0 < β) :
    (gib β H H).re - gs H ≤ Real.log (Fintype.card n) / β := by
  set p := gw β H hH with hp
  have Z0 : 0 < pf β H := pf_pos hH β
  have p0 : ∀ k, 0 < p k := gw_pos hH β
  have hz : ((∑ k, Real.exp (-β * eE H hH k) : ℝ) : ℂ) = (pf β H : ℂ) := by
    have t := trace_fcal hH (fun x => (Real.exp (-β * x) : ℂ))
    refine Complex.ext ?_ (by simp only [Complex.ofReal_im])
    rw [Complex.ofReal_re, Complex.ofReal_re]; unfold pf gexp; rw [t, Complex.re_sum]; rfl
  have psum : ∑ k, p k = 1 := by
    have h : ∑ k, Real.exp (-β * eE H hH k) = pf β H := by exact_mod_cast hz
    rw [hp]; unfold gw; rw [← Finset.sum_div, h]; exact div_self Z0.ne'
  have logp : ∀ k, Real.log (p k) = -β * eE H hH k - Real.log (pf β H) := fun k => by
    rw [hp]; unfold gw; rw [Real.log_div (Real.exp_pos _).ne' Z0.ne', Real.log_exp]
  have E : (gib β H H).re = ∑ k, p k * eE H hH k := by
    have : gib β H H = ((∑ k, p k * eE H hH k : ℝ):ℂ) := by
      rw [gib_eq hH, rot_H hH]; push_cast; simp only [diagonal_apply_eq]; rfl
    rw [this, Complex.ofReal_re]
  have c0 : (0:ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have j := jen (a := fun _ : n => (1:ℝ)) (fun _ => zero_le_one) p0 c0 (by simp)
  simp only [mul_one, psum, one_mul] at j
  rw [one_div, Real.log_inv, Finset.sum_congr rfl fun k _ => by rw [logp k]] at j
  have e : ∑ k, p k * (-β * eE H hH k - Real.log (pf β H)) = -β * (gib β H H).re - Real.log (pf β H) := by
    rw [E, Finset.mul_sum, show Real.log (pf β H) = ∑ k, p k * Real.log (pf β H) by rw [← Finset.sum_mul, psum, one_mul], ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, psum]; ring
  rw [e] at j
  have g : -(β⁻¹ * Real.log (pf β H)) ≤ gs H := gs_ge_of hH fun v hv => by
    have := lower_of_pf hH hβ v; rw [hv] at this; simpa using this
  rw [le_div_iff₀ hβ]
  have g2 := mul_le_mul_of_nonneg_left g hβ.le
  have : β * -(β⁻¹ * Real.log (pf β H)) = - Real.log (pf β H) := by field_simp
  rw [this] at g2; linarith
lemma log_fock (L : ℕ) [NeZero L] : Real.log (Fintype.card (Fock L)) ≤ 8 * Nn L := by
  rw [card_fock, Real.log_pow]
  have e : ((L^2 : ℕ) : ℝ) = Nn L := by unfold Nn; push_cast; rfl
  have hlog : Real.log 256 ≤ 8 := by
    have h256 : (256:ℝ) = 2^8 := by norm_num
    rw [h256, Real.log_pow]; have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); norm_num at this ⊢; linarith
  rw [e]; nlinarith [Nn_pos (L := L)]
lemma nS_bd {L : ℕ} [NeZero L] {τ : SOp L} (h : IsState τ) : |(ex τ (nS L)).re| ≤ Nn L := by
  have b : ∀ x : Site L, 0 ≤ (ex τ ((bS L x)ᴴ * bS L x)).re ∧ (ex τ ((bS L x)ᴴ * bS L x)).re ≤ 1 := fun x =>
    ⟨ex_sq_nn h _, (ex_le h _).trans (pow_le_one₀ (opN_nonneg _) (bS_le _))⟩
  unfold nS; rw [ex_sum', Complex.re_sum, abs_of_nonneg (Finset.sum_nonneg fun x _ => (b x).1)]
  refine (Finset.sum_le_sum fun x _ => (b x).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
lemma eX_le {L : ℕ} [NeZero L] (μ : ℝ) : eX L μ ≤ EX L + |μ| * Nn L := by
  obtain ⟨v, v1, v2⟩ := gs_att (HX_h (L := L))
  have h := ex_ge_gs (vst_state v1) (HX L - (μ:ℂ) • nS L)
  rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul, ex_vstv, v2] at h
  have b : |μ * (ex (vst v) (nS L)).re| ≤ |μ| * Nn L := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (nS_bd (vst_state v1)) (abs_nonneg _)
  have := (abs_le.mp b).1
  show gs _ ≤ gs (HX L) + _; linarith

/-- **Lemma H.3** -/
theorem H_3_proof {D : Local} (hD : D.Good) : ∃ C ε1 : ℝ, 0 ≤ C ∧ 0 < ε1 ∧ ε1 ≤ 1 ∧ H_3 D C ε1 := by
  obtain ⟨C1, ε1, hC1, he1, h1⟩ := I_1z_proof hD
  have hg := g_pos hD
  refine ⟨(2 / D.g + 2) * (1 + 2 * C1) + 8, min (min (ε1/2) 1) (D.g / (2 * (C1 + 3))), by positivity, by positivity, (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  set C := (2 / D.g + 2) * (1 + 2 * C1) + 8 with hC
  intro ε h0 hl L nz hev hL4 μ hμ
  have l1 : ε < ε1 := lt_of_le_of_lt (hl.trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith)
  have l0 : ε ≤ 1 := hl.trans ((min_le_left _ _).trans (min_le_right _ _))
  have lg : ε ≤ D.g / (2 * (C1 + 3)) := hl.trans (min_le_right _ _)
  obtain ⟨up, low⟩ := H3pre hD hC1 h1 h0 l1 l0 lg hev hL4 hμ
  have hN := Nn_pos (L := L)
  have hH := Hmu_herm D L ε μ
  have gi : 0 < 2 / D.g := by positivity
  have hC2 : 2 * C1 ≤ C := by rw [hC]; nlinarith [mul_nonneg gi.le hC1]
  have hC3 : 2 / D.g ≤ C ∧ 2 / D.g * (2 * C1) ≤ C ∧ 2 ≤ C ∧ 1 ≤ C := by rw [hC]; have := mul_nonneg gi.le hC1; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have spin : ∀ ω : FOp L, IsState ω → eX L μ ≤ (ex (fill D ω) (HX L)).re - μ * (ex (fill D ω) (nS L)).re := fun ω st => by
    have := ex_ge_gs (fill_state hD st) (HX L - (μ:ℂ) • nS L)
    rw [ex_sub', ex_smul', Complex.sub_re, Complex.re_ofReal_mul] at this; exact this
  refine ⟨fun σ st => ⟨?_, ?_, fun x y => dual2 hD σ x y⟩, ?_, fun β hβ => ?_⟩
  · have a := low σ st; have b := spin σ st
    unfold failD excess
    set R := ∑ x, (ex σ (D.qF x)).re
    set E := (ex σ (Hmu D L ε μ)).re
    have k : D.g / (2 * ε^2) * R ≤ (E - gs (Hmu D L ε μ)) + Nn L * (2 * C1 * ε) := by linarith
    have Δ0 : 0 ≤ E - gs (Hmu D L ε μ) := sub_nonneg.mpr (ex_ge_gs st _)
    have k2 : R ≤ 2 / D.g * ε^2 * ((E - gs (Hmu D L ε μ)) + Nn L * (2 * C1 * ε)) := by
      calc R = 2 / D.g * ε^2 * (D.g / (2 * ε^2) * R) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
    rw [inv_mul_le_iff₀ hN]
    refine k2.trans ?_
    set Δ := E - gs (Hmu D L ε μ)
    have : Nn L * (C * ε^2 * (ε + Δ / Nn L)) = ε^2 * (C * Δ + Nn L * (C * ε)) := by field_simp; ring
    rw [this, show 2 / D.g * ε^2 * (Δ + Nn L * (2 * C1 * ε)) = ε^2 * (2 / D.g * Δ + Nn L * (2 / D.g * (2 * C1) * ε)) by ring]
    have m1 := mul_le_mul_of_nonneg_right hC3.1 Δ0
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC3.2.1 h0.le) hN.le
    exact mul_le_mul_of_nonneg_left (add_le_add m1 m2) (sq_nonneg _)
  · have a := low σ st
    have R0 : 0 ≤ D.g / (2 * ε^2) * ∑ x, (ex σ (D.qF x)).re := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => q_nn hD st x)
    have b : |μ * (ex (fill D σ) (nS L)).re| ≤ |μ| * Nn L := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (nS_bd (fill_state hD st)) (abs_nonneg _)
    have b2 := (abs_le.mp b).2; have c := eX_le (L := L) μ
    unfold excess
    set E := (ex σ (Hmu D L ε μ)).re
    have Δ0 : 0 ≤ E - gs (Hmu D L ε μ) := sub_nonneg.mpr (ex_ge_gs st _)
    rw [inv_mul_le_iff₀ hN]
    set Δ := E - gs (Hmu D L ε μ)
    have : Nn L * (C * (ε + |μ| + Δ / Nn L)) = C * Δ + Nn L * (C * ε) + C * (|μ| * Nn L) := by field_simp; ring
    rw [this]
    have m0 : 0 ≤ |μ| * Nn L := by positivity
    have m1 := mul_le_mul_of_nonneg_right hC3.2.2.2 Δ0
    have m2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 h0.le) hN.le
    have m3 := mul_le_mul_of_nonneg_right hC3.2.2.1 m0
    linarith
  · have lo : eX L μ - Nn L * (C1 * ε) ≤ gs (Hmu D L ε μ) := gs_ge_of hH fun v hv => by
      have st := vst_state hv
      have a := low _ st; have b := spin _ st
      have R0 : 0 ≤ D.g / (2 * ε^2) * ∑ x, (ex (vst v) (D.qF x)).re := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => q_nn hD st x)
      rw [ex_vstv v (Hmu D L ε μ)] at a; linarith
    have m : Nn L * (C1 * ε) ≤ C * ε * Nn L := by
      have : C1 ≤ C := by linarith
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this h0.le) hN.le; linarith
    rw [abs_le]; constructor <;> linarith
  · refine (gib_exc hH hβ).trans (div_le_div_of_nonneg_right ((log_fock L).trans ?_) hβ.le)
    refine mul_le_mul_of_nonneg_right ?_ hN.le; rw [hC]; have := mul_nonneg gi.le hC1; nlinarith
#print axioms H_3_proof
end FH.HX
